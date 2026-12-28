import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.FixedVertices
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D01_A01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D01_A02
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.UnionProd
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits SSet
open scoped Simplicial
open Specs.JointFoundations.FND08
namespace JointFoundations.FND08
namespace Fixed
universe u v
noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
variable {A B X Y : SSet.{u}}
open Subcomplex.Pairing.RankFunction
-- Each attachment may use the prescribed map on edges already in U.
def Fills {n : ℕ} (k : Fin (n+1)) (a : Δ[n] ⟶ B) (p : X ⟶ Y)
    (d : B ⟶ Y) {U : B.Subcomplex} (f : (U : SSet) ⟶ X) : Prop :=
  ∀ g : (Λ[n,k] : SSet) ⟶ X, g ≫ p = Λ[n,k].ι ≫ a ≫ d →
    (∀ (e : Δ[1] ⟶ (Λ[n,k] : SSet)) (b : Δ[1] ⟶ (U : SSet)),
      e ≫ Λ[n,k].ι ≫ a = b ≫ U.ι → e ≫ g = b ≫ f) →
    ∃ z : Δ[n] ⟶ X, Λ[n,k].ι ≫ z = g ∧ z ≫ p = a ≫ d

-- Extend over the rank filtration. Each partial map retains the initial
-- restriction and lies over the same base map, including at the colimit.
lemma extend {U : B.Subcomplex} (P : U.Pairing) [P.IsRegular]
    (p : X ⟶ Y) (d : B ⟶ Y) (f : (U : SSet) ⟶ X) (hf : f ≫ p = U.ι ≫ d)
    (h : ∀ s : P.II, Fills ((P.isUniquelyCodimOneFace s).index rfl)
      (yonedaEquiv.symm ((P.p s).val.cast (P.dim_p s)).simplex) p d f) :
    ∃ z : B ⟶ X, U.ι ≫ z = f ∧ z ≫ p = d := by
  let r := P.rankFunction
  let D := r.relativeCellComplex
  let T := fun i : ℕ => {g : (r.filtration i : SSet) ⟶ X //
    Subcomplex.homOfLE (r.le_filtration i) ≫ g = f ∧ g ≫ p = (r.filtration i).ι ≫ d}
  have step (i : ℕ) (g : T i) : ∃ z : T (i+1),
      Subcomplex.homOfLE (r.filtration_monotone (Nat.le_succ i)) ≫ z.val = g.val := by
    have lifts (c : r.Cell i) : ∃ z : Δ[c.dim+1] ⟶ X,
        c.horn.ι ≫ z = Cell.mapHorn r c ≫ g.val ∧ z ≫ p = c.map ≫ d := by
      apply h c.s
      · rw [Category.assoc,g.property.2,Cell.mapHorn_ι_assoc]; rfl
      · intro e b w
        have eq : e ≫ Cell.mapHorn r c = b ≫ Subcomplex.homOfLE (r.le_filtration i) := by
          apply (cancel_mono (r.filtration i).ι).mp
          rw [Category.assoc,Cell.mapHorn_ι,Category.assoc,Subcomplex.homOfLE_ι]
          exact w
        rw [← Category.assoc,eq,Category.assoc,g.property.1]
    choose z hz hp using lifts
    let l : r.sigmaStdSimplex i ⟶ X := Sigma.desc z
    have hl (c : r.Cell i) : c.ιSigmaStdSimplex ≫ l = z c := Sigma.ι_comp_desc _ _
    have w : r.t i ≫ g.val = r.m i ≫ l := by
      apply Sigma.hom_ext
      intro c
      change c.ιSigmaHorn ≫ _ = c.ιSigmaHorn ≫ _
      rw [← Category.assoc,c.ι_t,← Category.assoc,Cell.ι_m,Category.assoc,hl,hz]
    let a := (r.isPushout i).desc _ _ w
    have e := (r.isPushout i).inl_desc _ _ w
    refine ⟨⟨a,?_,?_⟩,e⟩
    · exact (Category.assoc (Subcomplex.homOfLE (r.le_filtration i)) _ a).trans
        ((congrArg (_ ≫ ·) e).trans g.property.1)
    · apply (r.isPushout i).hom_ext
      · rw [← Category.assoc,e,g.property.2,← Category.assoc]; rfl
      · rw [← Category.assoc,IsPushout.inr_desc]
        apply Sigma.hom_ext
        intro c
        change c.ιSigmaStdSimplex ≫ _ = c.ιSigmaStdSimplex ≫ _
        rw [← Category.assoc,hl,hp,← Category.assoc,c.ι_b,← Category.assoc]; rfl
  have init : Nonempty (T 0) := by
    refine ⟨⟨Subcomplex.homOfLE (show r.filtration 0 ≤ U from r.filtration_bot.le) ≫ f,?_,?_⟩⟩
    · rw [← Category.assoc]; exact Category.id_comp f
    · rw [Category.assoc,hf,← Category.assoc]; rfl
  let a : ∀ i, T i := Nat.rec init.some (fun i g => (step i g).choose)
  have link (i j : ℕ) (hij : i ≤ j) : D.F.map (homOfLE hij) ≫ (a j).val = (a i).val := by
    induction hij with
    | refl => simp
    | @step j hj ih =>
      rw [show homOfLE (Nat.le.step hj) = homOfLE hj ≫ homOfLE (Nat.le_succ j) from rfl,
        Functor.map_comp,Category.assoc]
      exact (congrArg (_ ≫ ·) (step j (a j)).choose_spec).trans ih
  let C : Cocone D.F := ⟨X,⟨fun i => (a i).val,by
    intro i j e
    exact (link i j (leOfHom e)).trans (Category.comp_id _).symm⟩⟩
  let z := D.isColimit.desc C
  have fac (i : ℕ) : (r.filtration i).ι ≫ z = (a i).val := D.isColimit.fac C i
  refine ⟨z,?_,D.isColimit.hom_ext (fun i => ?_)⟩
  · rw [← (a 0).property.1,← fac,Subcomplex.homOfLE_ι_assoc]
  · change (r.filtration i).ι ≫ z ≫ p = _
    rw [← Category.assoc,fac,(a i).property.2]
    rfl

lemma core {U : B.Subcomplex} (P : U.PairingCore) [P.IsProper] [P.pairing.IsRegular]
    (p : X ⟶ Y) (d : B ⟶ Y) (f : (U : SSet) ⟶ X) (hf : f ≫ p = U.ι ≫ d)
    (h : ∀ s : P.ι, Fills (P.index s) (yonedaEquiv.symm (P.simplex s)) p d f) :
    ∃ z : B ⟶ X, U.ι ≫ z = f ∧ z ≫ p = d := by
  apply extend P.pairing p d f hf
  intro s
  obtain ⟨t,rfl⟩ := P.equivII.surjective s
  have eq : ((P.pairing.p (P.equivII t)).val.cast (P.pairing.dim_p (P.equivII t))).simplex =
      P.simplex t := by
    obtain ⟨_,e⟩ := (SSet.S.ext_iff' _ _).mp (congrArg (fun a : U.N => a.toS) (P.type₁_pairing t).symm)
    exact e
  rw [eq]
  simpa using h t


lemma invConst [Quasicategory X] (x : X _⦋0⦌) :
    InvertibleSegment (SSet.const (X := Δ[1]) x) := by
  refine ⟨x,x,Edge.id x,?_,inferInstanceAs (IsIso (𝟙 (vertex x)))⟩
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  rw [Edge.id_edge]; change X.map _ x = X.map _ x; congr 3; exact Subsingleton.elim _ _

open Blocks
abbrev Box (n : ℕ) (k : Fin (n+2)) (m : ℕ) :=
  Subcomplex.unionProd.{u} Λ[n+1,k] ∂Δ[m+1]

def Row {n m : ℕ} {k : Fin (n+2)} (f : (Box n k m : SSet) ⟶ X)
    (i : Fin (m+2)) : Prop :=
  ∀ b : Δ[1] ⟶ (Box n k m : SSet),
    (yonedaEquiv (b ≫ (Box n k m).ι)).2 0 = i →
    (yonedaEquiv (b ≫ (Box n k m).ι)).2 1 = i →
    ∃ x, b ≫ f = SSet.const x

lemma start [Quasicategory X] [Quasicategory Y] {n m : ℕ}
    (p : X ⟶ Y) (hp : InnerFibration p) (d : Δ[n+1] ⊗ Δ[m+1] ⟶ Y)
    (f : (Box n 0 m : SSet) ⟶ X) (hr : Row f 0)
    {l : ℕ} (hl : 2 ≤ l) (s : (Δ[n+1] ⊗ Δ[m+1]) _⦋l⦌)
    (h0 : s.2 0 = 0) (h1 : s.2 ⟨1,by omega⟩ = 0) :
    Fills 0 (yonedaEquiv.symm s) p d f := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hl
  intro g hg he
  let a := stdSimplex.{u}.map (left ⦋1⦌ ⦋r⦌)
  have ha : Subcomplex.range a ≤ Λ[2+r,0] := by
    rw [Subcomplex.range_eq_ofSimplex,Subcomplex.ofSimplex_le_iff,mem_horn_iff_notMem_range]
    refine ⟨⟨2,by omega⟩,by simp,?_⟩
    rintro ⟨j,hj⟩
    have : j.val = 2 := congrArg Fin.val hj
    omega
  let e := Subcomplex.lift a ha
  let w := a ≫ yonedaEquiv.symm s
  have hw : (yonedaEquiv w).2 0 = 0 ∧ (yonedaEquiv w).2 1 = 0 := by
    unfold w a
    rw [yonedaEquiv_symm_naturality_left,Equiv.apply_symm_apply]
    exact ⟨h0,h1⟩
  have hb : Subcomplex.range w ≤ Box n 0 m := by
    rw [Subcomplex.range_eq_ofSimplex,Subcomplex.ofSimplex_le_iff,Subcomplex.mem_unionProd_iff]
    left
    intro sur
    obtain ⟨j,hj⟩ := sur 1
    change (yonedaEquiv w).2 j = 1 at hj
    fin_cases j
    · exact zero_ne_one (hw.1.symm.trans hj)
    · exact zero_ne_one (hw.2.symm.trans hj)
  let b := Subcomplex.lift w hb
  obtain ⟨x,hx⟩ := hr b hw.1 hw.2
  apply (Outer.bothOuter p hp r).1 g _ hg e rfl
  rw [he e b (by rw [← Category.assoc]; rfl),hx]
  exact invConst x

open prodStdSimplex
-- The pairing inserts the missing level before its successor. When
-- insertion is initial, the common row of the pair must be zero.
lemma first [Quasicategory X] [Quasicategory Y] {n m : ℕ}
    (p : X ⟶ Y) (hp : InnerFibration p) (d : Δ[n+1] ⊗ Δ[m+1] ⟶ Y)
    (f : (Box n 0 m : SSet) ⟶ X) (hf : f ≫ p = (Box n 0 m).ι ≫ d) (hr : Row f 0) :
    ∃ z, (Box n 0 m).ι ≫ z = f ∧ z ≫ p = d := by
  apply core (pairingCore (0 : Fin (n+1)) (m+1)) p d f hf
  intro t
  change pairingCore.Type₁ (0 : Fin (n+1)) (m+1) at t
  let s := (t.x.cast t.hd).simplex
  change Fills t.index.castSucc (yonedaEquiv.symm s) p d f
  by_cases hi : t.index = 0
  · rw [hi,Fin.castSucc_zero]
    have h₁ : s.2 (Fin.succ 0) = s.2 0 := by
      have hh := t.isIndex.simplex_snd_succ
      rw [hi] at hh
      exact hh
    obtain ⟨i,hi'⟩ := pairingCore.mem_range_right t.x t.hd 0
    have h₀ : s.2 0 = 0 := le_antisymm
      ((stdSimplex.monotone_apply s.2 i.zero_le).trans_eq hi') (Fin.zero_le _)
    have hl : 2 ≤ t.d+1 := by
      obtain ⟨j,hj⟩ := pairingCore.mem_range_right t.x t.hd 1
      change s.2 j = 1 at hj
      by_contra! hh
      change Fin (t.d+2) at j
      have : j = 0 ∨ j = Fin.succ 0 := by
        have aux (d : ℕ) (hd : d+1 < 2) (i : Fin (d+2)) : i = 0 ∨ i = Fin.succ 0 := by
          obtain rfl : d = 0 := by omega
          fin_cases i <;> decide
        exact aux t.d hh j
      rcases this with rfl | rfl
      · exact zero_ne_one (h₀.symm.trans hj)
      · exact zero_ne_one ((h₁.trans h₀).symm.trans hj)
    exact start p hp d f hr hl s h₀ (h₁.trans h₀)
  · have h := hp.mem _ (horn_ι_mem_innerHornInclusions
      (Fin.pos_iff_ne_zero.mpr (mt Fin.castSucc_eq_zero_iff.mp hi)) (Fin.castSucc_lt_last _))
    intro g hg _
    let sq : CommSq g _ p _ := ⟨hg⟩
    exact ⟨sq.lift,sq.fac_left,sq.fac_right⟩

def subIso {U : A.Subcomplex} {V : B.Subcomplex} (e : A ≅ B)
    (h : V.preimage e.hom = U) : (U : SSet) ≅ (V : SSet) :=
  let h' : U.preimage e.inv = V := by rw [← h,← Subcomplex.preimage_comp,e.inv_hom_id,Subcomplex.preimage_id]
  { hom := Subcomplex.homOfLE h.ge ≫ V.fromPreimage e.hom
    inv := Subcomplex.homOfLE h'.ge ≫ U.fromPreimage e.inv
    hom_inv_id := by
      apply (cancel_mono U.ι).mp
      simp only [Category.assoc,Subcomplex.fromPreimage_ι,Subcomplex.homOfLE_ι_assoc,
        Subcomplex.fromPreimage_ι_assoc,e.hom_inv_id,Category.comp_id,Category.id_comp,Subcomplex.homOfLE_ι]
    inv_hom_id := by
      apply (cancel_mono V.ι).mp
      simp only [Category.assoc,Subcomplex.fromPreimage_ι,Subcomplex.homOfLE_ι_assoc,
        Subcomplex.fromPreimage_ι_assoc,e.inv_hom_id,Category.comp_id,Category.id_comp,Subcomplex.homOfLE_ι] }

lemma opInner (p : X ⟶ Y) (hp : InnerFibration p) : InnerFibration (opFunctor.map p) := by
  constructor
  rintro _ _ _ ⟨i,h0,hn⟩
  apply (opEquivalence.toAdjunction.hasLiftingProperty_iff _ p).mp
  have h₁ := Fin.rev_lt_rev.mpr hn
  have h₂ := Fin.rev_lt_rev.mpr h0
  rw [Fin.rev_last] at h₁
  rw [Fin.rev_zero] at h₂
  refine (HasLiftingProperty.iff_of_arrow_iso_left ?_ p).mp (hp.mem _ (.intro i.rev h₁ h₂))
  exact Arrow.isoMk (subIso (stdSimplex.opIso _).symm (op_horn i)) (stdSimplex.opIso _).symm rfl

lemma opQC [Quasicategory X] : Quasicategory X.op :=
  (quasicategory_iff_of_isTerminal (opFunctor.map (terminal.from X))
    (IsTerminal.isTerminalObj opEquivalence.{u}.functor _ terminalIsTerminal)).mpr
      (opInner _ inferInstance)

-- Reverse the parameter and the cell together to exchange the outer horns.
lemma last [Quasicategory X] [Quasicategory Y] {n m : ℕ}
    (p : X ⟶ Y) (hp : InnerFibration p) (d : Δ[n+1] ⊗ Δ[m+1] ⟶ Y)
    (f : (Box n (Fin.last _) m : SSet) ⟶ X)
    (hf : f ≫ p = (Box n (Fin.last _) m).ι ≫ d) (hr : Row f (Fin.last _)) :
    ∃ z, (Box n (Fin.last _) m).ι ≫ z = f ∧ z ≫ p = d := by
  let U := Box.{u} n (Fin.last _) m
  let V := Box.{u} n 0 m
  let e : Δ[n+1] ⊗ Δ[m+1] ≅ (Δ[n+1] ⊗ Δ[m+1] : SSet.{u}).op :=
    ((stdSimplex.opIso _).symm ⊗ᵢ (stdSimplex.opIso _).symm) ≪≫ Functor.Monoidal.μIso opFunctor _ _
  have h : U.op.preimage e.hom = V := by
    dsimp [U,V,Box,e]
    rw [Subcomplex.preimage_comp,Subcomplex.preimage_op_unionProd,Subcomplex.preimage_unionProd,
      op_boundary,op_horn,Fin.rev_last]
  let a : (V : SSet) ≅ (U : SSet).op := subIso e h
  have ha : a.hom ≫ opFunctor.map U.ι = V.ι ≫ e.hom := rfl
  have hr' : Row (a.hom ≫ opFunctor.map f) 0 := by
    intro b h0 h1
    let c : Δ[1] ⟶ (U : SSet) := yonedaEquiv.symm (opObjEquiv (yonedaEquiv (b ≫ a.hom)))
    have hc (i : Fin 2) : (yonedaEquiv (c ≫ U.ι)).2 i =
        ((yonedaEquiv (b ≫ V.ι)).2 i.rev).rev := by
      unfold c
      rw [yonedaEquiv_comp,Equiv.apply_symm_apply,yonedaEquiv_comp,yonedaEquiv_comp]
      rfl
    obtain ⟨x,hx⟩ := hr c (by rw [hc]; change ((yonedaEquiv (b ≫ V.ι)).2 1).rev = _; rw [h1,Fin.rev_zero])
      (by rw [hc]; change ((yonedaEquiv (b ≫ V.ι)).2 0).rev = _; rw [h0,Fin.rev_zero])
    refine ⟨opObjEquiv.symm x,?_⟩
    apply yonedaEquiv.injective
    rw [← Category.assoc,yonedaEquiv_comp,opFunctor_map]
    have hx' := congrArg yonedaEquiv hx
    unfold c at hx'
    rw [yonedaEquiv_comp,Equiv.apply_symm_apply] at hx'
    rw [hx']
    rfl
  have := opQC (X := X)
  have := opQC (X := Y)
  obtain ⟨z,hz,hp'⟩ := first (opFunctor.map p) (opInner _ hp) (e.hom ≫ opFunctor.map d)
    (a.hom ≫ opFunctor.map f) (by rw [Category.assoc,← Functor.map_comp,hf,Functor.map_comp,
      ← Category.assoc,ha,Category.assoc]) hr'
  let w := opEquivalence.functor.preimage (X := Δ[n+1] ⊗ Δ[m+1]) (Y := X) (e.inv ≫ z)
  have hw : opFunctor.map w = e.inv ≫ z := opEquivalence.functor.map_preimage _
  refine ⟨w,opEquivalence.functor.map_injective ?_,opEquivalence.functor.map_injective ?_⟩
  · change opFunctor.map (U.ι ≫ w) = opFunctor.map f
    apply (cancel_epi a.hom).mp
    rw [Functor.map_comp,hw,← Category.assoc,ha,Category.assoc,e.hom_inv_id_assoc,hz]
  · change opFunctor.map (w ≫ p) = opFunctor.map d
    rw [Functor.map_comp,hw,Category.assoc,hp',e.inv_hom_id_assoc]

open Subcomplex.unionProd
lemma rowOf {n m : ℕ} {k : Fin (n+2)} (f : (Box n k m : SSet) ⟶ X)
    (b : Δ[0] ⟶ (∂Δ[m+1] : SSet)) (i : Fin (m+2))
    (hb : (yonedaEquiv (b ≫ ∂Δ[m+1].ι)) 0 = i)
    (x : X _⦋0⦌) (h : Δ[n+1] ◁ b ≫ ι₁ Λ[n+1,k] ∂Δ[m+1] ≫ f = SSet.const x) :
    Row f i := by
  intro a ha ha'
  let t : Δ[1] ⟶ Δ[n+1] ⊗ Δ[0] := CartesianMonoidalCategory.lift
    (a ≫ (Box n k m).ι ≫ fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
  have e : a = t ≫ Δ[n+1] ◁ b ≫ ι₁ Λ[n+1,k] ∂Δ[m+1] := by
    apply (cancel_mono (Box n k m).ι).mp
    apply yonedaEquiv.injective
    apply Prod.ext
    · rfl
    · apply stdSimplex.ext
      intro j
      have aux : (yonedaEquiv ((t ≫ Δ[n+1] ◁ b ≫ ι₁ Λ[n+1,k] ∂Δ[m+1]) ≫
          (Box n k m).ι)).2 j = i := by
        let l : ⦋1⦌ ⟶ ⦋0⦌ := SimplexCategory.const _ _ 0
        have w := congr($( (b ≫ ∂Δ[m+1].ι).naturality l.op )
          (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))
        change ((b ≫ ∂Δ[m+1].ι).app _ _ : Δ[m+1] _⦋1⦌) j = _
        exact (congrArg (fun y : Δ[m+1] _⦋1⦌ => y j) w).trans hb
      rw [aux]
      fin_cases j
      · exact ha
      · exact ha'
  refine ⟨x,?_⟩
  rw [e,Category.assoc,Category.assoc,h,SSet.comp_const]

lemma cell [Quasicategory X] [Quasicategory Y] {n m : ℕ} {k : Fin (n+2)}
    (p : X ⟶ Y) (hp : InnerFibration p) (d : Δ[n+1] ⊗ Δ[m+1] ⟶ Y)
    (f : (Λ[n+1,k] : SSet) ⊗ Δ[m+1] ⟶ X)
    (g : Δ[n+1] ⊗ (∂Δ[m+1] : SSet) ⟶ X)
    (w : (Λ[n+1,k] : SSet) ◁ ∂Δ[m+1].ι ≫ f = Λ[n+1,k].ι ▷ _ ≫ g)
    (hf : f ≫ p = Λ[n+1,k].ι ▷ _ ≫ d)
    (hg : g ≫ p = Δ[n+1] ◁ ∂Δ[m+1].ι ≫ d)
    (hr : ∀ i : Fin (m+2), (k = 0 ∧ i = 0) ∨ (k = Fin.last _ ∧ i = Fin.last _) →
      ∃ (b : Δ[0] ⟶ (∂Δ[m+1] : SSet)) (x : X _⦋0⦌),
        (yonedaEquiv (b ≫ ∂Δ[m+1].ι)) 0 = i ∧ Δ[n+1] ◁ b ≫ g = SSet.const x) :
    ∃ z, Λ[n+1,k].ι ▷ Δ[m+1] ≫ z = f ∧ Δ[n+1] ◁ ∂Δ[m+1].ι ≫ z = g ∧ z ≫ p = d := by
  suffices ∀ a : (Box n k m : SSet) ⟶ X, a ≫ p = (Box n k m).ι ≫ d →
      (∀ i, (k = 0 ∧ i = 0) ∨ (k = Fin.last _ ∧ i = Fin.last _) → Row a i) →
      ∃ z, (Box n k m).ι ≫ z = a ∧ z ≫ p = d by
    let q := Subcomplex.unionProd.isPushout Λ[n+1,k] ∂Δ[m+1]
    let a := q.desc g f w.symm
    have e : a ≫ p = (Box n k m).ι ≫ d := by
      apply q.hom_ext
      · rw [← Category.assoc,IsPushout.inl_desc,hg]; rfl
      · rw [← Category.assoc,IsPushout.inr_desc,hf]; rfl
    have r (i) (hi : (k = 0 ∧ i = 0) ∨ (k = Fin.last _ ∧ i = Fin.last _)) : Row a i := by
      obtain ⟨b,x,hb,hx⟩ := hr i hi
      apply rowOf a b i hb x
      rw [IsPushout.inl_desc,hx]
    obtain ⟨z,hz,hp'⟩ := this a e r
    exact ⟨z,by rw [← ι₂_ι,Category.assoc,hz,IsPushout.inr_desc],
      by rw [← ι₁_ι,Category.assoc,hz,IsPushout.inl_desc],hp'⟩
  intro a ha r
  by_cases h : k = 0
  · subst k
    exact first p hp d a ha (r 0 (.inl ⟨rfl,rfl⟩))
  by_cases h' : k = Fin.last _
  · subst k
    exact last p hp d a ha (r _ (.inr ⟨rfl,rfl⟩))
  have hl := innerAnodyneExtensions_unionProd_ι' Λ[n+1,k] ∂Δ[m+1]
    (.horn_ι (Fin.pos_of_ne_zero h) (Fin.lt_last_iff_ne_last.mpr h')) p hp.mem
  let sq : CommSq a (Box n k m).ι p d := ⟨ha⟩
  exact ⟨sq.lift,sq.fac_left,sq.fac_right⟩

end
end Fixed

theorem fixedTarget : fixedTargetType.{u} := by
  intro X _ n H f g y w b hb hy
  have := Outer.qcPoint (terminalIsTerminal (C := SSet.{u}))
  obtain ⟨z,hz,he,_⟩ := Fixed.cell (n := n) (m := 0) (k := Fin.last _) (terminal.from X)
    inferInstance (terminal.from _) f g w (Subsingleton.elim _ _) (Subsingleton.elim _ _) (by
      intro i hi
      rcases hi with ⟨h,_⟩|⟨_,rfl⟩
      · simp at h
      · exact ⟨b,y,by rw [hb]; rfl,hy⟩)
  exact ⟨z,hz,he⟩

namespace Fixed
noncomputable section
variable {A B X Y D H T : SSet.{u}}
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

structure Problem (H D B X Y : SSet.{u}) where
  i : H ⟶ D
  p : X ⟶ Y
  d : B ⟶ Y
  x : (Δ[0] ⟶ B) → X _⦋0⦌
  f : H ⊗ B ⟶ X

namespace Problem
variable (q : Problem H D B X Y)
structure Good (b : T ⟶ B) (g : D ⊗ T ⟶ X) : Prop where
  horn : H ◁ b ≫ q.f = q.i ▷ T ≫ g
  base : g ≫ q.p = snd _ _ ≫ b ≫ q.d
  rows : FixedRows g (fun a => q.x (a ≫ b))

lemma Good.res {q : Problem H D B X Y} {b : T ⟶ B} {g : D ⊗ T ⟶ X}
    (h : q.Good b g) (a : A ⟶ T) : q.Good (a ≫ b) (D ◁ a ≫ g) where
  horn := by rw [MonoidalCategory.whiskerLeft_comp,Category.assoc,h.horn,whisker_exchange_assoc]
  base := by rw [Category.assoc,h.base,whiskerLeft_snd_assoc,Category.assoc]
  rows := by
    intro v
    rw [← Category.assoc,← MonoidalCategory.whiskerLeft_comp,h.rows]; simp

-- A simplex is a simplex of B together with a compatible extension over it.
-- Its projection will lift all boundaries, hence all monomorphisms.
def space : (B ⊗ (ihom D).obj X).Subcomplex where
  obj n := {s | q.Good (yonedaEquiv.symm s ≫ fst _ _) (uncurry (yonedaEquiv.symm s ≫ snd _ _))}
  map := by
    intro n m f s hs
    change q.Good (yonedaEquiv.symm s ≫ fst _ _) (uncurry (yonedaEquiv.symm s ≫ snd _ _)) at hs
    change q.Good (yonedaEquiv.symm _ ≫ fst _ _) (uncurry (yonedaEquiv.symm _ ≫ snd _ _))
    simpa only [Quiver.Hom.op_unop,← Category.assoc,← uncurry_natural_left,yonedaEquiv_symm_naturality_left]
      using hs.res (stdSimplex.map f.unop)

abbrev proj := q.space.ι ≫ fst _ _
abbrev ev (a : T ⟶ (q.space : SSet)) := uncurry (a ≫ q.space.ι ≫ snd _ _)

lemma extTensor {g h : D ⊗ T ⟶ X} (he : ∀ (n : ℕ) (s : Δ[n] ⟶ T),
    D ◁ s ≫ g = D ◁ s ≫ h) : g = h := by
  suffices curry g = curry h by rw [← uncurry_curry g,← uncurry_curry h,this]
  ext ⟨⟨n⟩⟩ x
  have e := congrArg curry (he n (yonedaEquiv.symm x))
  rw [curry_natural_left,curry_natural_left] at e
  have w := congrArg yonedaEquiv e
  rwa [yonedaEquiv_comp,yonedaEquiv_comp,Equiv.apply_symm_apply] at w

lemma good (a : T ⟶ (q.space : SSet)) : q.Good (a ≫ q.proj) (q.ev a) := by
  have h (n : ℕ) (s : Δ[n] ⟶ T) : q.Good (s ≫ a ≫ q.proj) (D ◁ s ≫ q.ev a) := by
    have hs := (yonedaEquiv (s ≫ a)).property
    change q.Good (yonedaEquiv.symm (yonedaEquiv (s ≫ a ≫ q.space.ι)) ≫ fst _ _)
      (uncurry (yonedaEquiv.symm (yonedaEquiv (s ≫ a ≫ q.space.ι)) ≫ snd _ _)) at hs
    simpa only [Equiv.symm_apply_apply,Category.assoc,uncurry_natural_left,proj,ev] using hs
  constructor
  · apply extTensor
    intro n s
    rw [whisker_exchange_assoc,← Category.assoc,← MonoidalCategory.whiskerLeft_comp]
    exact (h n s).horn
  · apply extTensor
    intro n s
    rw [whiskerLeft_snd_assoc,← Category.assoc]
    simpa only [Category.assoc] using (h n s).base
  · intro v
    simpa using (h 0 v).rows (𝟙 _)

lemma pack {b : T ⟶ B} {g : D ⊗ T ⟶ X} (h : q.Good b g) :
    ∃ a : T ⟶ (q.space : SSet), a ≫ q.proj = b ∧ q.ev a = g := by
  let t := CartesianMonoidalCategory.lift b (curry g)
  have ht : Subcomplex.range t ≤ q.space := by
    rintro ⟨⟨n⟩⟩ _ ⟨s,rfl⟩
    change q.Good (yonedaEquiv.symm (t.app _ s) ≫ fst _ _)
      (uncurry (yonedaEquiv.symm (t.app _ s) ≫ snd _ _))
    unfold t
    rw [← yonedaEquiv_symm_comp,Category.assoc,Category.assoc, lift_fst,lift_snd,
      uncurry_natural_left,uncurry_curry]
    exact h.res _
  refine ⟨Subcomplex.lift t ht,?_,?_⟩
  · rw [proj,Subcomplex.lift_ι_assoc]; exact lift_fst _ _
  · rw [ev,Subcomplex.lift_ι_assoc,show t ≫ snd _ _ = curry g from lift_snd _ _,uncurry_curry]

lemma ext {a b : T ⟶ (q.space : SSet)} (h : a ≫ q.proj = b ≫ q.proj)
    (he : q.ev a = q.ev b) : a = b := by
  apply (cancel_mono q.space.ι).mp
  apply CartesianMonoidalCategory.hom_ext
  · simpa only [Category.assoc,proj] using h
  · simpa only [Category.assoc,ev,curry_uncurry] using congrArg curry he

lemma lift
    (h : ∀ (m : ℕ) (b : Δ[m] ⟶ B) (g : D ⊗ (∂Δ[m] : SSet) ⟶ X),
      q.Good (∂Δ[m].ι ≫ b) g → ∃ z, D ◁ ∂Δ[m].ι ≫ z = g ∧ q.Good b z)
    (j : A ⟶ B) [Mono j] (g : D ⊗ A ⟶ X) (hg : q.Good j g) :
    ∃ z, D ◁ j ≫ z = g ∧ q.Good (𝟙 B) z := by
  have tr : IsTrivialKanFibration q.proj := by
    intro m
    constructor
    intro a b sq
    have ga := q.good a
    rw [sq.w] at ga
    obtain ⟨z,hz,goodz⟩ := h m b (q.ev a) ga
    obtain ⟨c,hc,ec⟩ := q.pack goodz
    refine ⟨⟨⟨c,?_,hc⟩⟩⟩
    apply q.ext
    · rw [Category.assoc,hc,sq.w]
    · rw [← hz,← ec]
      unfold ev
      rw [Category.assoc,uncurry_natural_left]
  obtain ⟨a,ha,ea⟩ := q.pack hg
  have := liftsAllMonos _ tr j
  let sq : CommSq a j q.proj (𝟙 B) := ⟨by rw [ha,Category.comp_id]⟩
  refine ⟨q.ev sq.lift,?_,by simpa only [sq.fac_right] using q.good sq.lift⟩
  refine Eq.trans ?_ ((congrArg q.ev sq.fac_left).trans ea)
  unfold ev
  rw [Category.assoc,uncurry_natural_left j]

end Problem


lemma vertexFactor {m : ℕ} (v : Δ[0] ⟶ (Δ[m+1] : SSet.{u})) :
    ∃ a : Δ[0] ⟶ (∂Δ[m+1] : SSet), a ≫ ∂Δ[m+1].ι = v := by
  have h : Subcomplex.range v ≤ ∂Δ[m+1] := by
    rw [Subcomplex.range_eq_ofSimplex,Subcomplex.ofSimplex_le_iff,boundary_obj_eq_univ 0 (m+1)]
    trivial
  exact ⟨Subcomplex.lift v h,rfl⟩

lemma relative [Quasicategory X] [Quasicategory Y] (p : X ⟶ Y) (hp : InnerFibration p)
    (d : B ⟶ Y) (j : A ⟶ B) [Mono j] (x : (Δ[0] ⟶ B) → X _⦋0⦌)
    (n : ℕ) (k : Fin (n+2)) (f : (Λ[n+1,k] : SSet) ⊗ B ⟶ X) (g : Δ[n+1] ⊗ A ⟶ X)
    (w : (Λ[n+1,k] : SSet) ◁ j ≫ f = Λ[n+1,k].ι ▷ A ≫ g)
    (hf : FixedRows f x) (hg : FixedRows g (fun a => x (a ≫ j)))
    (ef : f ≫ p = snd _ _ ≫ d) (eg : g ≫ p = snd _ _ ≫ j ≫ d) :
    ∃ z : Δ[n+1] ⊗ B ⟶ X, Λ[n+1,k].ι ▷ B ≫ z = f ∧ Δ[n+1] ◁ j ≫ z = g ∧
      FixedRows z x ∧ z ≫ p = snd _ _ ≫ d := by
  let H : SSet.{u} := Λ[n+1,k]
  let q : Problem H Δ[n+1] B X Y := ⟨Λ[n+1,k].ι,p,d,x,f⟩
  suffices ∃ z, Δ[n+1] ◁ j ≫ z = g ∧ q.Good (𝟙 B) z by
    obtain ⟨z,hz,hw,hb,hr⟩ := this
    refine ⟨z,?_,hz,?_,?_⟩
    · simpa [q] using hw.symm
    · simpa [q] using hr
    · simpa [q] using hb
  refine q.lift ?_ j g ⟨w,eg,hg⟩
  intro m b a ha
  cases m with
  | zero =>
    refine ⟨SSet.const (x b),?_,?_,?_,?_⟩
    · ext ⟨⟨l⟩⟩ ⟨_,s,hs⟩
      rw [boundary_zero] at hs
      exact False.elim hs
    · change H ◁ b ≫ f = Λ[n+1,k].ι ▷ _ ≫ _
      rw [hf,SSet.comp_const]
    · change SSet.const (x b) ≫ p = snd _ _ ≫ b ≫ d
      have h : SSet.const (X := H ⊗ Δ[0]) (x b) ≫ p = snd _ _ ≫ b ≫ d := by
        rw [← hf b,Category.assoc,ef,whiskerLeft_snd_assoc]
      obtain ⟨i,hi⟩ : ∃ i : Fin (n+2), i ≠ k := by
        by_cases e : k = 0
        · exact ⟨Fin.last _,by simp [e]⟩
        · exact ⟨0,Ne.symm e⟩
      let c : Δ[n+1] ⟶ H := SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (n+1))) ≫
        SSet.horn.ι k i hi
      have e := congrArg (fun z => c ▷ Δ[0] ≫ z) h
      simpa only [SSet.const_comp,SSet.comp_const,whiskerRight_snd_assoc] using e
    · intro v
      have e : v = 𝟙 _ := by
        apply yonedaEquiv.injective
        apply stdSimplex.obj₀Equiv.injective
        exact Fin.ext (by omega)
      subst v
      simp [q]
  | succ m =>
    have r (i : Fin (m+2)) : ∃ (v : Δ[0] ⟶ (∂Δ[m+1] : SSet)) (y : X _⦋0⦌),
        (yonedaEquiv (v ≫ ∂Δ[m+1].ι)) 0 = i ∧ Δ[n+1] ◁ v ≫ a = SSet.const y := by
      obtain ⟨v,hv⟩ := vertexFactor.{u} (m := m) (yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm i))
      exact ⟨v,_,by rw [hv,Equiv.apply_symm_apply]; rfl,ha.rows v⟩
    obtain ⟨z,hz,he,hb⟩ := cell (n := n) (m := m) (k := k) p hp (snd _ _ ≫ b ≫ d)
      (H ◁ b ≫ f) a (by rw [← Category.assoc,← MonoidalCategory.whiskerLeft_comp]; exact ha.horn)
      (by rw [Category.assoc,ef,whiskerLeft_snd_assoc,whiskerRight_snd_assoc])
      (by rw [whiskerLeft_snd_assoc,← Category.assoc ∂Δ[m+1].ι]; exact ha.base) (fun i _ => r i)
    refine ⟨z,he,hz.symm,hb,?_⟩
    intro v
    obtain ⟨u,rfl⟩ := vertexFactor v
    rw [MonoidalCategory.whiskerLeft_comp,Category.assoc,he]
    simpa using ha.rows u

-- An inner horn contains the spine, so every filler has the prescribed
-- projection to the ordinary nerve.
lemma nerveInner {C : Type u} [Category.{v} C] {E : SSet.{max u v}} [Quasicategory E]
    (p : E ⟶ nerve C) : InnerFibration p := by
  constructor
  rintro _ _ _ ⟨i,h0,hn⟩
  constructor
  intro a b sq
  obtain ⟨z,hz⟩ := Quasicategory.hornFilling h0 hn a
  refine ⟨⟨⟨z,hz.symm,?_⟩⟩⟩
  have e := sq.w
  rw [hz,Category.assoc] at e
  apply yonedaEquiv.injective
  apply (CategoryTheory.Nerve.strictSegal C).spineInjective
  apply SSet.Path.ext'
  intro j
  have eq := congrArg (fun t => ((horn.spineId i h0 hn).map t).arrow j) e
  dsimp only [StrictSegal.spineEquiv,Equiv.coe_fn_mk,spine_arrow]
  rw [show yonedaEquiv (z ≫ p) = ((z ≫ p).app _) (yonedaEquiv (𝟙 _)) by
    rw [← yonedaEquiv_comp,Category.id_comp],
    show yonedaEquiv b = b.app _ (yonedaEquiv (𝟙 _)) by rw [← yonedaEquiv_comp,Category.id_comp]]
  rw [← types_comp_apply,← (z ≫ p).naturality,types_comp_apply,
      ← types_comp_apply (b.app _) _,← b.naturality,types_comp_apply]
  exact eq

end
end Fixed

theorem fixedOverNerve : fixedOverNerveType.{u,v} := by
  intro C _ A B X _ p d j _ x n k f g w hf hg ef eg
  exact Fixed.relative p (Fixed.nerveInner p) d j x n k f g w hf hg ef eg

theorem fixedVertices : fixedVerticesType.{u} := by
  intro A B X _ j _ x n k f g w hf hg
  have := Outer.qcPoint (terminalIsTerminal (C := SSet.{u}))
  obtain ⟨z,hz,he,hr,_⟩ := Fixed.relative (terminal.from X) inferInstance (terminal.from B)
    j x n k f g w hf hg (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  exact ⟨z,hz,he,hr⟩

end JointFoundations.FND08
