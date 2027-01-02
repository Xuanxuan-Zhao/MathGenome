import Mathlib.LinearAlgebra.TensorProduct.Prod
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_A4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result1_A12
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.PrimeDescent
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.IntegralSplit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.QuadraticAlgebra

noncomputable section
open Module TensorProduct Matrix KTheoryFoundations
namespace IndexGeometry.TOP08.IntegralSurgery
open Quadratic

namespace Rational
open Witt
/-- A bundled rational space lets the ambient type vary with the diagonal word. -/
structure Space where
  V : Type
  [g : AddCommGroup V]
  [m : Module ℚ V]
  B : LinearMap.BilinForm ℚ V
attribute [instance] Space.g Space.m

def plus (X Y : Space) : Space where
  V := X.V × Y.V
  B := X.B.compl₁₂ (LinearMap.fst ..) (LinearMap.fst ..) +
       Y.B.compl₁₂ (LinearMap.snd ..) (LinearMap.snd ..)

def line (a : Line ℚ) : Space where
  V := ℚ
  B := a.val • LinearMap.mul ℚ ℚ

def word : List (Line ℚ) → Space
  | [] => { V := Fin 0 → ℚ, B := 0 }
  | a :: l => plus (line a) (word l)

def Iso (X Y : Space) := ∃ e : X.V ≃ₗ[ℚ] Y.V, ∀ x y, Y.B (e x) (e y) = X.B x y
variable {X Y Z : Space}

lemma refl (X) : Iso X X := ⟨LinearEquiv.refl ..,by intros; rfl⟩
lemma rev (h : Iso X Y) : Iso Y X := by
  obtain ⟨e,h⟩ := h
  exact ⟨e.symm, fun x y => by simpa using (h (e.symm x) (e.symm y)).symm⟩
lemma chain (h : Iso X Y) (k : Iso Y Z) : Iso X Z := by
  obtain ⟨e,h⟩ := h
  obtain ⟨f,k⟩ := k
  exact ⟨e.trans f,fun x y => (k _ _).trans (h _ _)⟩
lemma both {T} (h : Iso X Y) (k : Iso Z T) : Iso (plus X Z) (plus Y T) := by
  obtain ⟨e,h⟩ := h
  obtain ⟨f,k⟩ := k
  exact ⟨e.prodCongr f,fun x y => congrArg₂ (· + ·) (h x.1 y.1) (k x.2 y.2)⟩
lemma assoc (X Y Z) : Iso (plus (plus X Y) Z) (plus X (plus Y Z)) :=
  ⟨LinearEquiv.prodAssoc ℚ X.V Y.V Z.V,fun x y =>
    (add_assoc (X.B x.1.1 y.1.1) (Y.B x.1.2 y.1.2) (Z.B x.2 y.2)).symm⟩
lemma comm (X Y) : Iso (plus X Y) (plus Y X) :=
  ⟨LinearEquiv.prodComm ℚ X.V Y.V,fun x y => add_comm (Y.B x.2 y.2) (X.B x.1 y.1)⟩
lemma append (l r) : Iso (word (l ++ r)) (plus (word l) (word r)) := by
  induction l with
  | nil =>
    apply rev
    exact ⟨LinearEquiv.uniqueProd (R := ℚ) (M₂ := Fin 0 → ℚ) (M := (word r).V),
      fun x y => (zero_add ((word r).B x.2 y.2)).symm⟩
  | cons a l ih =>
    exact chain (both (refl (line a)) ih) (rev (assoc ..))

def part {V : Type} [AddCommGroup V] [Module ℚ V] (B : LinearMap.BilinForm ℚ V)
    (S : Submodule ℚ V) : Space where
  V := S
  B := B.restrict S

/-- Split off the first diagonal vector and identify its orthogonal complement recursively. -/
lemma diagonal {V : Type} [AddCommGroup V] [Module ℚ V] {B : LinearMap.BilinForm ℚ V}
    {S : Submodule ℚ V} {l} (hs : B.IsSymm) (d : Diag B S l) :
    Iso (word l) (part B S) := by
  induction d with
  | nil =>
    let : Subsingleton (word []).V := inferInstanceAs (Subsingleton (Fin 0 → ℚ))
    let : Subsingleton (part B ⊥).V := inferInstanceAs (Subsingleton (⊥ : Submodule ℚ V))
    refine ⟨LinearEquiv.ofSubsingleton (word []).V (part B ⊥).V,fun x y => ?_⟩
    simp [Subsingleton.elim x 0]
  | @cons S v a l hv ha _ ih =>
    refine chain (both (refl (line a)) ih) ?_
    let P := perp B S v
    let f : (ℚ × P) →ₗ[ℚ] S :=
      { toFun := fun x => ⟨x.1 • v + x.2.val,S.add_mem (S.smul_mem _ hv) x.2.property.1⟩
        map_add' := by intros; ext; simp [add_smul]; abel
        map_smul' := by intros; ext; simp [smul_add,mul_smul] }
    have hn : B v v ≠ 0 := ha.symm ▸ a.property
    have bij : Function.Bijective f := by
      constructor
      · apply (injective_iff_map_eq_zero f).mpr
        rintro ⟨t,w⟩ h
        have e : t • v + w.val = 0 := congrArg Subtype.val h
        have hw : B v w.val = 0 := w.property.2
        have he := congrArg (B v) e
        simp [hw,hn] at he
        subst t
        simp at e
        exact Prod.ext rfl e
      · intro y
        obtain ⟨t,w,hw,e⟩ := Witt.project hv hn y.property
        exact ⟨(t,⟨w,hw⟩),Subtype.ext e.symm⟩
    refine ⟨LinearEquiv.ofBijective f bij,?_⟩
    rintro ⟨t,w⟩ ⟨s,u⟩
    change ℚ at t s
    change ↥P at w u
    change B (t • v + w.val) (s • v + u.val) = a.val * (t*s) + B w.val u.val
    have hw : B w.val v = (0 : ℚ) := (hs.eq _ _).trans w.property.2
    have hu : B v u.val = 0 := u.property.2
    simp [hw,hu,ha]; ring

def Met (X : Space) : Prop :=
  ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℚ U) (_ : FiniteDimensional ℚ U)
    (f : U →ₗ[ℚ] X.V), Function.Injective f ∧
    finrank ℚ U + finrank ℚ U = finrank ℚ X.V ∧ ∀ x y, X.B (f x) (f y) = 0

lemma move (h : Iso X Y) (m : Met X) : Met Y := by
  obtain ⟨e,h⟩ := h
  obtain ⟨U,g,m,d,f,i,r,b⟩ := m
  exact ⟨U,g,m,d,e.toLinearMap.comp f,e.injective.comp i,r.trans e.finrank_eq,
    fun x y => (h _ _).trans (b x y)⟩

lemma congrMet (h : Iso X Y) : Met X ↔ Met Y := ⟨move h,move (rev h)⟩

/-- Cancel an opposite pair. On the kernel of the coordinate difference, the two
plane contributions cancel. If that difference vanishes identically, kill the first
coordinate instead. In either case projection is injective on the chosen kernel. -/
lemma plane (a : Line ℚ) (X : Space) [FiniteDimensional ℚ X.V] :
    Met (plus (line a) (plus (line (opp a)) X)) ↔ Met X := by
  have dim : finrank ℚ (plus (line a) (plus (line (opp a)) X)).V =
      1 + (1 + finrank ℚ X.V) := by
    change finrank ℚ (ℚ × ℚ × X.V) = _
    simp [finrank_prod]
  constructor
  · rintro ⟨U,g,m,d,f,i,r,b⟩
    rw [dim] at r
    change U →ₗ[ℚ] ℚ × ℚ × X.V at f
    change Function.Injective f at i
    let s := (LinearMap.fst ℚ ℚ (ℚ × X.V)).comp f
    let t := (LinearMap.fst ℚ ℚ X.V).comp ((LinearMap.snd ℚ ℚ _).comp f)
    let v := (LinearMap.snd ℚ ℚ X.V).comp ((LinearMap.snd ℚ ℚ _).comp f)
    change ∀ x y, a.val * (s x * s y) + (-a.val * (t x * t y) + X.B (v x) (v y)) = 0 at b
    have ex : ∃ l : U →ₗ[ℚ] ℚ, (∀ x, l x = 0 → s x = t x) ∧
        ∀ x, l x = 0 → v x = 0 → x = 0 := by
      by_cases he : ∀ x, s x = t x
      · refine ⟨s,fun x _ => he x,fun x hx hv => i ?_⟩
        rw [map_zero]
        exact Prod.ext hx (Prod.ext ((he x).symm.trans hx) hv)
      push Not at he
      obtain ⟨y,hy⟩ := he
      refine ⟨s-t,fun x h => sub_eq_zero.mp h,fun x h hv => i ?_⟩
      have hst : s x = t x := sub_eq_zero.mp h
      have e := b x y
      rw [hv,map_zero,LinearMap.zero_apply] at e
      have hz : s x = 0 := by
        apply (mul_eq_zero.mp (show (a.val * (s y - t y)) * s x = 0 by
          rw [← hst] at e
          linear_combination e)).resolve_left (mul_ne_zero a.property (sub_ne_zero.mpr hy))
      rw [map_zero]
      exact Prod.ext hz (Prod.ext (hst.symm.trans hz) hv)
    obtain ⟨l,h,k⟩ := ex
    let n := finrank ℚ U - 1
    have hn : finrank ℚ (Fin n → ℚ) ≤ finrank ℚ (LinearMap.ker l) := by
      have h₁ := l.finrank_range_add_finrank_ker
      have h₂ := (LinearMap.range l).finrank_le
      simp at h₂
      simp [n]; omega
    obtain ⟨j,hj⟩ := finrank_le_iff_exists_linearMap.mp hn
    let w := (LinearMap.ker l).subtype.comp j
    refine ⟨Fin n → ℚ,inferInstance,inferInstance,inferInstance,v.comp w,?_,?_,?_⟩
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      apply hj
      rw [map_zero]
      exact Subtype.ext (k (w x) (j x).property hx)
    · simp [n]; omega
    · intro x y
      have e := b (w x) (w y)
      rw [h (w x) (j x).property,h (w y) (j y).property] at e
      change X.B (v (w x)) (v (w y)) = 0
      linear_combination e
  · rintro ⟨U,g,m,d,f,i,r,b⟩
    let s := LinearMap.fst ℚ ℚ U
    let j := s.prod (s.prod (f.comp (LinearMap.snd ℚ ℚ U)))
    refine ⟨ℚ × U,inferInstance,inferInstance,inferInstance,j,?_,?_,?_⟩
    · exact fun x y e => Prod.ext (congrArg (fun z : ℚ × ℚ × X.V => z.1) e)
        (i (congrArg (fun z : ℚ × ℚ × X.V => z.2.2) e))
    · rw [dim,finrank_prod,finrank_self]; omega
    · intro x y
      change a.val * (x.1*y.1) + (-a.val * (x.1*y.1) + X.B (f x.2) (f y.2)) = 0
      rw [b]; ring

lemma finiteWord (l) : FiniteDimensional ℚ (word l).V := by
  induction l with
  | nil => exact inferInstanceAs (FiniteDimensional ℚ (Fin 0 → ℚ))
  | cons a l ih => exact inferInstanceAs (FiniteDimensional ℚ (ℚ × (word l).V))

lemma cycleWord (p l q) : Met (word (p ++ l ++ q)) ↔ Met (word (l ++ (q ++ p))) := by
  rw [List.append_assoc,← List.append_assoc l]
  exact congrMet (chain (append ..) (chain (comm ..) (rev (append ..))))

/-- Allow arbitrary surrounding words so the induction covers the additive closure. -/
lemma stableMet {l r} (h : Stable l r) (p q) :
    Met (word (p ++ l ++ q)) ↔ Met (word (p ++ r ++ q)) := by
  induction h generalizing p q with
  | refl => rfl
  | symm _ ih => exact (ih p q).symm
  | trans _ _ ih ih' => exact (ih p q).trans (ih' p q)
  | add s t _ ih => simpa only [List.append_assoc] using ih (p ++ s) (t ++ q)
  | move m =>
    rw [cycleWord,cycleWord p _ q]
    cases m with
    | basis hs d e =>
      exact congrMet (chain (append ..) (chain
        (both (chain (diagonal hs d) (rev (diagonal hs e))) (refl _)) (rev (append ..))))
    | plane a =>
      let := finiteWord (q ++ p)
      exact plane a (word (q ++ p))

lemma lagrangian {V : Type} [AddCommGroup V] [Module ℚ V] {B : LinearMap.BilinForm ℚ V}
    {l} (hs : B.IsSymm) (d : Diag B ⊤ l) (h : Stable l []) :
    ∃ W : Submodule ℚ V, finrank ℚ W + finrank ℚ W = finrank ℚ V ∧
      ∀ x ∈ W, ∀ y ∈ W, B x y = 0 := by
  have z : Met (word []) := by
    refine ⟨Fin 0 → ℚ,inferInstance,inferInstance,inferInstance,LinearMap.id,
      Function.injective_id,?_,fun _ _ => rfl⟩
    change _ = finrank ℚ (Fin 0 → ℚ)
    simp
  have m : Met (word l) := by simpa using (stableMet h [] []).mpr z
  obtain ⟨U,g,m,d',f,i,r,b⟩ := move (diagonal hs d) m
  let j : U →ₗ[ℚ] V := (⊤ : Submodule ℚ V).subtype.comp f
  have ij : Function.Injective j := Subtype.val_injective.comp i
  refine ⟨LinearMap.range j,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj ij,r]
    exact (Submodule.topEquiv (R := ℚ) (M := V)).finrank_eq
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact b x y

end Rational

abbrev Z (n : ℕ) := Fin n → ℤ
abbrev SF (r n : ℕ) := SimpleForm Unit (2*r) n
variable {n m r : ℕ}

lemma simple (A : FiniteGL (Lambda Unit) n) : Simple A :=
  (MatrixCriterion.trivialProof Unit).elim _ _

@[simp] lemma eps (r : ℕ) : epsilon Unit (2*r) = 1 := by simp [epsilon,pow_mul]
@[simp] lemma barId (a : Lambda Unit) : bar a = a := by
  obtain ⟨z,rfl⟩ := aug.symm.surjective a
  rw [aug,MonoidAlgebra.uniqueRingEquiv_symm_apply,bar_single,inv_one]

def down (x : Columns Unit n) : Z n := fun i => aug (x i)
def up (x : Z n) : Columns Unit n := fun i => aug.symm (x i)

@[simp] lemma down_up (x : Z n) : down (up x) = x := by ext; simp [down,up]
@[simp] lemma up_down (x : Columns Unit n) : up (down x) = x := by funext i; exact aug.symm_apply_apply _
@[simp] lemma down_unit (i : Fin n) : down (unitColumn Unit i) = Pi.single i 1 := by
  ext; simp only [down,unitColumn,Pi.single_apply,apply_ite aug,map_one,map_zero]

def B (F : SF r n) := (matrix F).toBilin'

lemma pair (F : SF r n) (x y : Columns Unit n) :
    B F (down x) (down y) = aug (F.val.pairing x y) := by
  have ex (z : Columns Unit n) : z = ∑ i, rightMul (unitColumn Unit i) (z i) := by
    funext j
    simp [Finset.sum_apply,rightMul_apply,unitColumn,Pi.single_apply,ite_mul]
  have h := F.property.1
  conv_rhs => rw [ex x,ex y]
  simp only [B,toBilin'_apply,down,matrix,Matrix.map_apply,Quadratic.gram,of_apply,h.sumL,h.sumR,
    h.mul_left,h.mul_right,barId,map_sum,map_mul,mul_assoc]

lemma atUp (F : SF r n) (x y : Z n) :
    B F x y = aug (F.val.pairing (up x) (up y)) := by simpa using pair F (up x) (up y)

/-- The diagonal law determines the refinement in the trivial group ring. -/
lemma refineUnique (F : SF r n) (x : Columns Unit n) :
    F.val.refinement x = project (2*r) (aug.symm (B F (down x) (down x) / 2)) ∧
    2 ∣ B F (down x) (down x) := by
  obtain ⟨a,ha⟩ : ∃ a, project (2*r) a = F.val.refinement x :=
    QuotientAddGroup.mk'_surjective _ _
  have e : B F (down x) (down x) = 2 * aug a := by
    rw [pair,F.property.1.diagonal x a ha,eps,barId,one_mul,map_add,two_mul]
  rw [e,Int.mul_ediv_cancel_left _ (by decide : (2:ℤ) ≠ 0),RingEquiv.symm_apply_apply]
  exact ⟨ha.symm,dvd_mul_right ..⟩

def gl (e : Z n ≃ₗ[ℤ] Z n) : FiniteGL ℤ n :=
  ⟨LinearMap.toMatrix' e.toLinearMap,LinearMap.toMatrix' e.symm.toLinearMap,
    by rw [← LinearMap.toMatrix'_comp]; simp,
    by rw [← LinearMap.toMatrix'_comp]; simp⟩

def act (A : FiniteGL ℤ n) : Z n ≃ₗ[ℤ] Z n :=
  LinearMap.GeneralLinearGroup.toLinearEquiv (Matrix.GeneralLinearGroup.toLin A)

lemma dualMat (D : LinearMap.BilinForm ℤ (Z n)) (hs : D.IsSymm) :
    LinearMap.BilinForm.toMatrix' D =
      LinearMap.toMatrix' ((Pi.basisFun ℤ (Fin n)).dualBasis.equivFun.toLinearMap.comp D) := by
  ext i j
  simp [LinearMap.BilinForm.toMatrix'_apply,LinearMap.toMatrix'_apply,Basis.equivFun_apply,
    hs.eq (Pi.single i 1) (Pi.single j 1)]

lemma bij (D : LinearMap.BilinForm ℤ (Z n)) (hs : D.IsSymm) :
    Function.Bijective D ↔ IsUnit (LinearMap.BilinForm.toMatrix' D) := by
  rw [dualMat D hs]
  let e := (Pi.basisFun ℤ (Fin n)).dualBasis.equivFun
  constructor
  · intro h
    exact (gl ((LinearEquiv.ofBijective D h).trans e)).isUnit
  · rintro ⟨A,hA⟩
    have eq : D = ((act A).trans e.symm).toLinearMap := by
      apply LinearMap.ext; intro x
      change D x = e.symm (A.val *ᵥ x)
      rw [hA,LinearMap.toMatrix'_mulVec]
      exact (e.symm_apply_apply _).symm
    rw [eq]
    exact LinearEquiv.bijective _

lemma unitMat (F : SF r n) : IsUnit (matrix F) := by
  obtain ⟨A,hA,_⟩ := F.property.2
  unfold matrix
  rw [← hA]
  exact (FiniteGL.map aug.toRingHom n A).isUnit

lemma good (F : SF r n) : IntegralSplit.Good (B F) := by
  have hs : (B F).IsSymm := by
    constructor
    intro x y
    rw [atUp,atUp,F.property.1.hermitian,eps,barId,one_mul]
  refine ⟨hs,fun x => by simpa using (refineUnique F (up x)).2,(bij _ hs).mpr ?_⟩
  rw [B,LinearMap.BilinForm.toMatrix'_toBilin']
  exact unitMat F

lemma projInj : Function.Injective (project (G := Unit) (2*r)) := by
  intro x y h
  obtain ⟨a,ha⟩ := (relation_iff (k := 2*r) (x-y)).mp (by rw [map_sub,h,sub_self])
  simpa only [eps,barId,one_mul,sub_self,eq_comm (a := (0 : Lambda Unit)),sub_eq_zero] using ha

/-- Every even unimodular integral pairing supplies a simple quadratic object. -/
lemma realize (r : ℕ) (D : LinearMap.BilinForm ℤ (Z n)) (h : IntegralSplit.Good D) :
    ∃ F : SF r n, B F = D := by
  let q (x : Columns Unit n) := D (down x) (down x) / 2
  have hq (x) : D (down x) (down x) = 2 * q x := by
    exact (Int.mul_ediv_cancel' (h.2.1 _)).symm
  let F : Form Unit (2*r) n :=
    ⟨fun x y => aug.symm (D (down x) (down y)),fun x => project _ (aug.symm (q x))⟩
  have add (x y : Columns Unit n) : down (x+y) = down x + down y :=
    funext fun i => map_add aug (x i) (y i)
  have mul (x : Columns Unit n) (a) : down (rightMul x a) = aug a • down x := by
    funext i
    change aug (x i * a) = aug a * aug (x i)
    rw [map_mul,mul_comm]
  have law : QuadraticLaws F := by
    constructor
    · intros; simp only [F,add,map_add]
    · intro x y a
      simp only [F,mul,map_smul,smul_eq_mul,map_mul,RingEquiv.symm_apply_apply]
      rw [mul_comm]
    · intros; simp only [F,add,map_add,LinearMap.add_apply]
    · intros; simp only [F,mul,map_smul,LinearMap.smul_apply,smul_eq_mul,map_mul,
        RingEquiv.symm_apply_apply,barId]
    · intro x y
      simp only [F,eps,barId,one_mul,h.1.eq (down y) (down x)]
    · intro x y
      have e := hq (x+y)
      rw [add,map_add D,LinearMap.add_apply,map_add,map_add,h.1.eq (down y) (down x),
        hq x,hq y] at e
      have eq : q (x+y) = q x + q y + D (down x) (down y) := by omega
      simp only [F,eq,map_add]
    · intro x a b hb
      have eb : b = aug.symm (q x) := projInj hb
      have e := hq (rightMul x a)
      rw [mul,map_smul D,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,hq x] at e
      have eq : q (rightMul x a) = aug a * q x * aug a := by
        apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
        linear_combination -e
      simp only [F,eq,eb,map_mul,RingEquiv.symm_apply_apply,barId]
    · intro x b hb
      have eb : b = aug.symm (q x) := projInj hb
      simp only [F,eb,eps,one_mul,barId,hq x,two_mul (q x),map_add]
  have gm : Quadratic.gram F = (LinearMap.BilinForm.toMatrix' D).map aug.symm := by
    ext i j : 2
    simp only [Quadratic.gram,of_apply,F,down_unit,Matrix.map_apply,LinearMap.BilinForm.toMatrix'_apply]
  obtain ⟨A,ha⟩ := (bij _ h.1).mp h.2.2
  let C := FiniteGL.map aug.symm.toRingHom n A
  have hc : C.val = Quadratic.gram F := by rw [gm,← ha]; rfl
  refine ⟨⟨F,law,C,hc,simple C⟩,?_⟩
  unfold B matrix
  change ((Quadratic.gram F).map aug).toBilin' = D
  rw [gm,show ((LinearMap.BilinForm.toMatrix' D).map aug.symm).map aug =
    LinearMap.BilinForm.toMatrix' D by ext i j; exact aug.apply_symm_apply _,toBilin'_toMatrix']

def blocks (n m : ℕ) : Z (n+m) ≃ₗ[ℤ] Z n × Z m :=
  { toFun := fun x => (x ∘ Fin.castAdd m,x ∘ Fin.natAdd n)
    invFun := fun p => Fin.append p.1 p.2
    left_inv := by intro x; funext i; refine Fin.addCases ?_ ?_ i <;> simp
    right_inv := by intro p; ext <;> simp
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

lemma left (x : Z (n+m)) : (blocks n m x).1 = x ∘ Fin.castAdd m := rfl
lemma right (x : Z (n+m)) : (blocks n m x).2 = x ∘ Fin.natAdd n := rfl

lemma sigTransfer {V : Type} [AddCommGroup V] [Module ℝ V]
    (D : LinearMap.BilinForm ℤ (Z n)) (C : LinearMap.BilinForm ℝ V)
    (e : (ℝ ⊗[ℤ] Z n) ≃ₗ[ℝ] V)
    (h : ∀ x y, C (e (1 ⊗ₜ[ℤ] x)) (e (1 ⊗ₜ[ℤ] y)) = (D x y : ℝ)) :
    integralSignature D = signature C := by
  apply signature_congr _ _ e
  have he : C.compl₁₂ e.toLinearMap e.toLinearMap = D.baseChange ℝ := by
    apply LinearMap.BilinForm.ext_basis ((Pi.basisFun ℤ (Fin n)).baseChange ℝ)
    intro i j
    rw [Basis.baseChange_apply,Basis.baseChange_apply,LinearMap.BilinForm.baseChange_tmul]
    simp only [LinearMap.compl₁₂_apply,LinearEquiv.coe_coe,h,zsmul_eq_mul,mul_one]
  exact fun x y => DFunLike.congr_fun (DFunLike.congr_fun he x) y

lemma div8 (F : SF r n) : (8:ℤ) ∣ integralSignature (B F) := by
  have hs : (matrix F).IsSymm := by
    ext i j
    change matrix F j i = matrix F i j
    rw [← toBilin'_single (matrix F) j i,← toBilin'_single (matrix F) i j]
    exact (good F).1.eq _ _
  have he (x : Z n) : _root_.Even (x ⬝ᵥ matrix F *ᵥ x) := by
    rw [← toBilin'_apply',even_iff_two_dvd]
    exact (good F).2.1 _
  let c := (Pi.basisFun ℤ (Fin n)).baseChange ℝ
  have eq : integralSignature (B F) = signature (Gauss.realMat (matrix F)).toBilin' := by
    apply signature_congr _ _ c.equivFun
    have h : (Gauss.realMat (matrix F)).toBilin'.compl₁₂ c.equivFun.toLinearMap
        c.equivFun.toLinearMap = (B F).baseChange ℝ := by
      apply LinearMap.BilinForm.ext_basis c
      intro i j
      change (Gauss.realMat (matrix F)).toBilin' (c.equivFun (c i)) (c.equivFun (c j)) = _
      have ec (k) : c.equivFun (c k) = Pi.single k 1 := by ext; simp [Basis.equivFun_self,Pi.single_apply,eq_comm]
      rw [ec,ec,toBilin'_single]
      simp [c,B,Gauss.realMat,toBilin'_single,zsmul_eq_mul]
    exact fun x y => DFunLike.congr_fun (DFunLike.congr_fun h x) y
  rw [eq]
  exact evenUnimodularSignature _ hs ((isUnit_iff_isUnit_det _).mp (unitMat F)) he

lemma sigSum (F : SF r n) (H : SF r m) :
    integralSignature (B (sumForm F H)) = integralSignature (B F) + integralSignature (B H) := by
  unfold integralSignature
  rw [← signature_orthogonalSum]
  let e := (LinearEquiv.baseChange ℤ ℝ _ _ (blocks n m)).trans
    (TensorProduct.prodRight ℤ ℝ ℝ (Z n) (Z m))
  apply sigTransfer _ _ e
  intro x y
  have h : B (sumForm F H) x y = B F (blocks n m x).1 (blocks n m y).1 +
      B H (blocks n m x).2 (blocks n m y).2 := by
    rw [atUp,atUp,atUp,← map_add]
    rfl
  rw [h,Int.cast_add]
  simp [e,orthogonalSum,zsmul_eq_mul]

lemma action (A : FiniteGL (Lambda Unit) n) (x : Columns Unit n) :
    act (FiniteGL.map aug.toRingHom n A) (down x) = down (A.val *ᵥ x) := by
  change (A.val.map aug) *ᵥ down x = _
  funext i
  simp only [down,mulVec,dotProduct,Matrix.map_apply,map_sum,map_mul]

lemma sigIso (F H : SF r n) (A) (h : SimpleIsometry F.val H.val A) :
    integralSignature (B F) = integralSignature (B H) := by
  let e := act (FiniteGL.map aug.toRingHom n A)
  apply sigTransfer _ _ (LinearEquiv.baseChange ℤ ℝ _ _ e)
  intro x y
  obtain ⟨u,rfl⟩ := (show Function.Surjective (@down n) from fun z => ⟨up z,down_up z⟩) x
  obtain ⟨v,rfl⟩ := (show Function.Surjective (@down n) from fun z => ⟨up z,down_up z⟩) y
  simp only [e,LinearEquiv.baseChange_tmul,LinearMap.BilinForm.baseChange_tmul,action,pair,
    h.2.1,zsmul_eq_mul,mul_one]

lemma hypPair (r n : ℕ) (x y : Z (n+n)) :
    B (hypForm Unit (2*r) n) x y =
    (blocks n n x).1 ⬝ᵥ (blocks n n y).2 + (blocks n n y).1 ⬝ᵥ (blocks n n x).2 := by
  rw [atUp]
  change aug (crossTerm (n := n) (up x) (up y) +
    epsilon Unit (2*r) * bar (crossTerm (n := n) (up y) (up x))) = _
  simp only [eps,one_mul,barId,crossTerm,up,map_add,map_sum,map_mul,
    RingEquiv.apply_symm_apply,dotProduct,left,right,Function.comp_apply]

lemma sigHyp (r n : ℕ) : integralSignature (B (hypForm Unit (2*r) n)) = 0 := by
  let b := blocks n n
  let e := (b.trans ((LinearEquiv.neg ℤ).prodCongr (LinearEquiv.refl ℤ (Z n)))).trans b.symm
  have be (x) : blocks n n (e x) = (-(blocks n n x).1,(blocks n n x).2) :=
    b.apply_symm_apply _
  let D := B (hypForm Unit (2*r) n)
  have he : integralSignature D = signature (-(D.baseChange ℝ)) := by
    apply sigTransfer _ _ (LinearEquiv.baseChange ℤ ℝ _ _ e)
    intro x y
    simp only [LinearEquiv.baseChange_tmul,LinearMap.neg_apply,LinearMap.BilinForm.baseChange_tmul,
      zsmul_eq_mul,mul_one,D,hypPair,be,neg_dotProduct,Int.cast_add,Int.cast_neg]
    ring
  rw [signature_neg] at he
  change integralSignature D = -integralSignature D at he
  change integralSignature D = 0
  omega

/-- Descend the undivided signature through the isometry, sum and plane relations. -/
lemma sigMap (r : ℕ) :
    ∃ g : Quadratic.Even Unit (2*r) →+ ℤ, ∀ {n} (F : SF r n),
      g (classOf F) = integralSignature (B F) := by
  let s : Objects Unit (2*r) → ℤ := fun x => integralSignature (B x.2)
  refine ⟨QuotientAddGroup.lift _ (FreeAbelianGroup.lift s) ?_,?_⟩
  · apply (AddSubgroup.closure_le _).mpr
    intro x hx
    apply AddMonoidHom.mem_ker.mpr
    cases hx with
    | iso F H A h =>
      simp only [map_sub,sub_eq_zero,generator,FreeAbelianGroup.lift_apply_of]
      exact sigIso F H A h
    | sum F H D h =>
      have hd : D = sumForm F H := Subtype.ext h
      subst D
      simp only [map_sub,sub_eq_zero,map_add,generator,FreeAbelianGroup.lift_apply_of]
      exact sigSum F H
    | @hyp n D h =>
      have hd : D = hypForm Unit (2*r) n := Subtype.ext h
      subst D
      rw [generator,FreeAbelianGroup.lift_apply_of]
      exact sigHyp r n
  · intro n F
    change FreeAbelianGroup.lift s (generator F) = _
    rw [generator,FreeAbelianGroup.lift_apply_of]

/-- Use the integral splitting as the columns of a simple hyperbolic basis. -/
lemma splitZero (F : SF r n) (hn : m+m = n) (e f : Fin m → Z n)
    (he : ∀ i j, B F (e i) (e j) = 0) (hf : ∀ i j, B F (f i) (f j) = 0)
    (hef : ∀ i j, B F (e i) (f j) = if i = j then 1 else 0)
    (hb : Function.Bijective (fun p : Z m × Z m =>
      (∑ i, p.1 i • e i) + ∑ i, p.2 i • f i)) : classOf F = 0 := by
  subst n
  let M : Gauss.Mat (m+m) := Matrix.of fun j i => Fin.append e f i j
  have bijM : Function.Bijective M.toLin' := by
    have eq : ⇑M.toLin' = (fun p : Z m × Z m =>
        (∑ i, p.1 i • e i) + ∑ i, p.2 i • f i) ∘ (blocks m m) := by
      funext x j
      simp only [Matrix.toLin'_apply,mulVec,dotProduct,Fin.sum_univ_add,M,of_apply,
        Fin.append_left,Fin.append_right,Function.comp_apply,left,right,Pi.add_apply,
        Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      simp [mul_comm]
    rw [eq]
    exact hb.comp (blocks m m).bijective
  let A := FiniteGL.map aug.symm.toRingHom (m+m) (gl (LinearEquiv.ofBijective M.toLin' bijM))
  have a : A.val = M.map aug.symm := by
    change (LinearMap.toMatrix' M.toLin').map aug.symm = _
    rw [LinearMap.toMatrix'_toLin']
  have van (x y : Z (m+m)) (h : B F x y = 0) : F.val.pairing (up x) (up y) = 0 := by
    apply aug.injective
    rw [← atUp,h,map_zero]
  have ref (x : Z (m+m)) (h : B F x x = 0) : F.val.refinement (up x) = 0 := by
    rw [(refineUnique F (up x)).1,down_up,h]
    simp
  rw [← class_hyp Unit (2*r) m]
  symm
  apply class_iso _ _ A
  apply standard_basis F.property.1 A (simple A) (fun i => up (e i)) (fun i => up (f i))
  · intro i j
    rw [a,Matrix.map_apply]
    simp only [M,of_apply,Fin.append_left,up]
  · intro i j
    rw [a,Matrix.map_apply]
    simp only [M,of_apply,Fin.append_right,up]
  · exact fun i j => van _ _ (he i j)
  · exact fun i => ref _ (he i i)
  · exact fun i j => van _ _ (hf i j)
  · exact fun i => ref _ (hf i i)
  · intro i j
    apply aug.injective
    rw [← atUp,hef,apply_ite aug,map_zero,map_one]

lemma zeroClass (F : SF r n) (hz : integralSignature (B F) = 0) : classOf F = 0 := by
  have h := good F
  obtain ⟨l,d,s⟩ := Witt.unimodularZero (B F) h.1 h.2.2 hz
  obtain ⟨W,hw,hi⟩ := Rational.lagrangian (LinearMap.BilinForm.isSymm_iff.mpr (LinearMap.BilinForm.IsSymm.baseChange ℚ (LinearMap.BilinForm.isSymm_iff.mp h.1))) d s
  rw [finrank_baseChange] at hw
  obtain ⟨S,_,_,hr,hs,e,f,hef,hf,hb⟩ := IntegralSplit.lift (B F) h W hw hi
  have hn : finrank ℤ S + finrank ℤ S = n := by simpa [Z] using hr
  exact splitZero F hn (fun i => e i) f
    (fun i j => hs _ (e i).property _ (e j).property) hf hef hb

/-- TOP08-4.A4. The divided signature identifies the simple surgery group with ℤ. -/
theorem dividedSignature : dividedSignatureSpec := by
  intro r
  obtain ⟨g,hg⟩ := sigMap r
  have dv (x) : (8:ℤ) ∣ g x := by
    obtain ⟨⟨n,F⟩,rfl⟩ := class_surjective Unit (2*r) x
    exact (hg F).symm ▸ div8 F
  let f : Quadratic.Even Unit (2*r) →+ ℤ :=
    { toFun := fun x => g x / 8
      map_zero' := by simp
      map_add' := by
        intro x y
        apply mul_left_cancel₀ (by decide : (8:ℤ) ≠ 0)
        rw [mul_add,Int.mul_ediv_cancel' (dv _),Int.mul_ediv_cancel' (dv _),
          Int.mul_ediv_cancel' (dv _),map_add] }
  have he {n} (F : SF r n) : 8 * f (classOf F) = integralSignature (B F) :=
    (Int.mul_ediv_cancel' (dv _)).trans (hg F)
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    obtain ⟨⟨n,F⟩,h⟩ := class_surjective Unit (2*r) x
    change classOf F = x at h
    subst x
    exact zeroClass F (by rw [← he,hx,mul_zero])
  have sur : Function.Surjective f := by
    obtain ⟨_,_,_,_,_,D,_,hd,h8⟩ := IntegralSplit.eight
    obtain ⟨F,hF⟩ := realize r D hd
    have e := he F
    rw [hF,h8] at e
    have one : f (classOf F) = 1 := by omega
    intro z
    exact ⟨z • classOf F,by rw [map_zsmul,one,zsmul_eq_mul,mul_one,Int.cast_id]⟩
  exact ⟨AddEquiv.ofBijective f ⟨inj,sur⟩,fun F => he F⟩

end IndexGeometry.TOP08.IntegralSurgery
