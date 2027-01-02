import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ComplexThomTransition
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
import Batteries.Tactic.OpenPrivate

noncomputable section
open JointGeometry.Spectra.Specs Topology TopologicalSpace
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.ComplexThomTransition
open OrthogonalSpec ThomLevels ThomRingSpec ComplexThomTransitionSpec
variable {A : Utower} {a b c : ℕ}


open ThomRingSpec (sum)

def middle (a b : ℕ) : Fin ((a+a)+(b+b)) ≃ Fin ((a+b)+(a+b)) :=
  (finCongr (Nat.add_assoc a a (b+b))).trans
    ((sum (Equiv.refl _) (finCongr (Nat.add_assoc a b b)).symm).trans
      ((sum (Equiv.refl _) (sum finAddFlip (Equiv.refl _))).trans
        ((sum (Equiv.refl _) (finCongr (Nat.add_assoc b a b))).trans
          (finCongr (Nat.add_assoc a b (a+b))).symm)))

theorem middle_mul (R : ThomRingSpec.Ring A) (x y : A.level a) (z w : A.level b) :
    R.act (middle a b) (R.mul _ _ (R.mul _ _ x y) (R.mul _ _ z w)) =
      R.mul _ _ (R.mul _ _ x z) (R.mul _ _ y w) := by
  have back (i j k) (u : A.level i) (v : A.level j) (t : A.level k) :
      R.act (finCongr (Nat.add_assoc i j k)).symm (R.mul _ _ u (R.mul _ _ v t)) =
        R.mul _ _ (R.mul _ _ u v) t := by
    rw [← R.assoc,← R.comp,Equiv.self_trans_symm,R.id]
  unfold middle
  simp only [R.comp,R.assoc,R.natural,R.id,back,R.symm]

theorem interleave_left (i : Fin a) : interleave a (Fin.castAdd a i) = slots a (i,0) := by
  have h : finCongr (two_mul a).symm (Fin.castAdd a i) =
      finProdFinEquiv ((0 : Fin 2),i) := by ext; simp [finProdFinEquiv]
  simp [interleave,h]

theorem interleave_right (i : Fin a) : interleave a (Fin.natAdd a i) = slots a (i,1) := by
  have h : finCongr (two_mul a).symm (Fin.natAdd a i) =
      finProdFinEquiv ((1 : Fin 2),i) := by ext; simp [finProdFinEquiv,add_comm]
  simp only [interleave,Equiv.trans_apply,h,Equiv.symm_apply_apply]; rfl

private theorem al (i : Fin a) :
    finCongr (Nat.add_assoc a b c) ((i.castAdd b).castAdd c) = i.castAdd (b+c) := by
  ext; simp

private theorem am (i : Fin b) :
    finCongr (Nat.add_assoc a b c) ((i.natAdd a).castAdd c) = (i.castAdd c).natAdd a := by
  ext; simp

private theorem ar (i : Fin c) :
    finCongr (Nat.add_assoc a b c) (i.natAdd (a+b)) = (i.natAdd b).natAdd a := by
  ext; simp [add_assoc]

private theorem bl (i : Fin a) :
    (finCongr (Nat.add_assoc a b c)).symm (i.castAdd (b+c)) = (i.castAdd b).castAdd c :=
  by ext; simp

private theorem bm (i : Fin b) :
    (finCongr (Nat.add_assoc a b c)).symm ((i.castAdd c).natAdd a) = (i.natAdd a).castAdd c :=
  by ext; simp

private theorem br (i : Fin c) :
    (finCongr (Nat.add_assoc a b c)).symm ((i.natAdd b).natAdd a) = i.natAdd (a+b) :=
  by ext; simp [add_assoc]


def moveV {m n : ℕ} (h : m = n) (v : V m) : V n :=
  WithLp.toLp 2 (v.ofLp ∘ (finCongr h).symm)

theorem rank (r : ℕ) : 2*r+1+1 = 2*(r+1) := by omega

lemma pack_next (r : ℕ) (y z : ℝ) (v : V (2*r)) :
    pack (r+1) (moveV (rank r) (prepend y (prepend z v))) =
      Fin.append (fun _ : Fin 1 => (⟨z,y⟩ : ℂ)) (pack r v) ∘
        (finCongr (Nat.add_comm 1 r)).symm := by
  funext i
  obtain ⟨i,rfl⟩ := (finCongr (Nat.add_comm 1 r)).surjective i
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    have h (j : Fin 2) :
        (finCongr (rank r)).symm (slots (r+1)
          (finCongr (Nat.add_comm 1 r) (i.castAdd r),j)) =
          j.castLE (by omega : 2 ≤ 2*r+1+1) := by
      ext; simp [slots,finProdFinEquiv,Fin.eq_zero i]; rfl
    simp only [pack,moveV,WithLp.ofLp_toLp,Function.comp_apply,h]
    rfl
  | right i =>
    rw [Fin.append_right]
    have h (j : Fin 2) :
        (finCongr (rank r)).symm (slots (r+1)
          (finCongr (Nat.add_comm 1 r) (i.natAdd 1),j)) =
          (slots r (i,j)).succ.succ := by
      have val {m n : ℕ} (h : m = n) (i : Fin n) : ((finCongr h).symm i).val = i.val := rfl
      ext; rw [val]; simp [slots,finProdFinEquiv]; omega
    simp only [pack,moveV,WithLp.ofLp_toLp,Function.comp_apply,h,prepend,Fin.cons_succ]

lemma next_mul (R : ThomRingSpec.Ring A) (r : ℕ) (y z : ℝ) (v : V (2*r))
    (w : ℂ) (x : A.level r) :
    R.act (interleave (r+1)) (R.mul _ _
      (R.η _ (OnePoint.some (pack _ (moveV (rank r) (prepend y (prepend z v))))))
      (shift R r w x)) =
    R.act (finCongr (rank r)) (shift R _ ⟨z,y⟩ (shift R _ w
      (R.act (interleave r) (R.mul _ _ (R.η _ (OnePoint.some (pack r v))) x)))) := by
  have idx :
      (middle 1 r).trans ((sum (finCongr (Nat.add_comm 1 r)) (finCongr (Nat.add_comm 1 r))).trans
        (interleave (r+1))) =
      (sum (Equiv.refl (Fin 2)) (interleave r)).trans
        ((finCongr (Nat.add_assoc 1 1 (2*r))).trans
        ((sum (Equiv.refl _) (finCongr (Nat.add_comm 1 (2*r)))).trans
        ((finCongr (Nat.add_comm 1 (2*r+1))).trans (finCongr (rank r))))) := by

    have eq : sum (Equiv.refl (Fin 1)) (finCongr (Nat.add_comm 1 (2*r))) = finCongr (congrArg (1+·) (Nat.add_comm 1 (2*r))) := by
      ext i; cases i using Fin.addCases <;> simp [sum,add_comm]
    rw [eq]
    ext i
    cases i using Fin.addCases <;> rename_i i <;> cases i using Fin.addCases <;>
      simp only [Equiv.trans_apply,middle,sum,finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,
        finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,interleave_left,interleave_right,
        al,am,ar,bl,bm,br,Equiv.refl_apply,finAddFlip_apply_castAdd,finAddFlip_apply_natAdd] <;>
      simp [slots,finProdFinEquiv] <;> try omega
    exact Nat.mod_eq_of_lt (by omega)
  unfold ThomRingSpec.shift
  rw [pack_next,← R.equivariant,← R.add,← R.natural,← middle_mul,← R.comp,← R.comp]
  rw [idx]
  simp only [R.comp,R.natural,R.id,R.assoc]

def par (r : ℝ) : I := ⟨(((orderIsoIooNegOneOne ℝ) r).val + 1)/2, by
  obtain ⟨h,g⟩ := ((orderIsoIooNegOneOne ℝ) r).property
  constructor <;> linarith⟩

lemma par_val (r : ℝ) : 2*(par r).val - 1 = ((orderIsoIooNegOneOne ℝ) r).val := by
  unfold par; dsimp; ring

def edge (t : I) : Prop := t = 0 ∨ t = 1

lemma par_edge (r : ℝ) : ¬edge (par r) := by
  have h := ((orderIsoIooNegOneOne ℝ) r).property
  rw [← par_val] at h
  rintro (e|e) <;> rw [e] at h <;> norm_num at h

lemma par_cases (t : I) : edge t ∨ ∃ r, t = par r := by
  by_cases h : edge t
  · exact .inl h
  have l : 0 < t.val := lt_of_le_of_ne t.property.1 (fun e => h (.inl (Subtype.ext e.symm)))
  have r : t.val < 1 := lt_of_le_of_ne t.property.2 (fun e => h (.inr (Subtype.ext e)))
  refine .inr ⟨(orderIsoIooNegOneOne ℝ).symm ⟨2*t.val-1,by constructor <;> linarith⟩,?_⟩
  apply Subtype.ext
  simp [par]

lemma par_open : IsOpenEmbedding par := by
  let e : Set.Ioo (-1 : ℝ) 1 ≃ₜ Set.Ioo (0 : I) 1 :=
    { toFun := fun r => ⟨⟨(r.val+1)/2, by obtain ⟨a,b⟩ := r.property; constructor <;> linarith⟩,
        by change 0 < (r.val+1)/2 ∧ (r.val+1)/2 < 1
           obtain ⟨a,b⟩ := r.property; constructor <;> linarith⟩
      invFun := fun t => ⟨2*t.val.val-1, by
        have a : 0 < t.val.val := t.property.1
        have b : t.val.val < 1 := t.property.2
        constructor <;> linarith⟩
      left_inv := by intro x; ext; dsimp; ring
      right_inv := by intro x; ext; dsimp; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
    (e.isOpenEmbedding.comp (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding)

def splitHead (n : ℕ) : ℝ × V n ≃ₜ V (n+1) where
  toFun p := prepend p.1 p.2
  invFun v := (v 0,WithLp.toLp 2 fun i => v i.succ)
  left_inv := by intro p; simp [prepend]
  right_inv := by intro v; ext i; cases i using Fin.cases <;> simp [prepend]
  continuous_toFun := by
    unfold prepend
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i; cases i using Fin.cases <;> simp <;> fun_prop
  continuous_invFun := by fun_prop

abbrev P (n : ℕ) := ℝ × ℝ × ℝ × ℝ × V n
abbrev Q (n : ℕ) := I × I × OnePoint (V (n+1+1))
def inc (n : ℕ) : P n → Q n := fun p =>
  (par p.1,par p.2.1,OnePoint.some (prepend p.2.2.1 (prepend p.2.2.2.1 p.2.2.2.2)))

lemma inc_open (n : ℕ) : IsOpenEmbedding (inc n) :=
  par_open.prodMap (par_open.prodMap (OnePoint.isOpenEmbedding_coe.comp
    ((splitHead (n+1)).isOpenEmbedding.comp
      ((Homeomorph.refl ℝ).isOpenEmbedding.prodMap (splitHead n).isOpenEmbedding))))

def face {n : ℕ} (q : Q n) := edge q.1 ∨ edge q.2.1 ∨ q.2.2 = ∞

lemma face_iff (n : ℕ) (q : Q n) : face q ↔ q ∉ Set.range (inc n) := by
  constructor
  · rintro h ⟨p,rfl⟩
    exact h.elim (par_edge _) (fun h => h.elim (par_edge _) (OnePoint.coe_ne_infty _))
  · rcases q with ⟨t,u,v⟩
    rcases par_cases t with h|⟨x,rfl⟩
    · exact fun _ => .inl h
    rcases par_cases u with h|⟨w,rfl⟩
    · exact fun _ => .inr (.inl h)
    cases v using OnePoint.rec with
    | infty => exact fun _ => .inr (.inr rfl)
    | coe v =>
      obtain ⟨⟨y,v⟩,rfl⟩ := (splitHead (n+1)).surjective v
      obtain ⟨⟨z,v⟩,rfl⟩ := (splitHead n).surjective v
      exact fun h => (h ⟨(x,w,y,z,v),rfl⟩).elim

/-- Interpolate from (x,w,y,z) to (z,x,y,w), fixing the old vector. -/
def rot {n : ℕ} (s : I) (p : P n) : P n :=
  let a := 1-s.val
  let b := s.val
  (a*p.1+b*p.2.2.2.1, a*p.2.1+b*p.1, p.2.2.1, a*p.2.2.2.1+b*p.2.1, p.2.2.2.2)

def unrot {n : ℕ} (s : I) (p : P n) : P n :=
  let a := 1-s.val
  let b := s.val
  let d := a^3+b^3
  ((a^2*p.1-a*b*p.2.2.2.1+b^2*p.2.1)/d,
   (a^2*p.2.1-a*b*p.1+b^2*p.2.2.2.1)/d, p.2.2.1,
   (a^2*p.2.2.2.1-a*b*p.2.1+b^2*p.1)/d, p.2.2.2.2)

lemma det (s : I) : (1-s.val)^3+s.val^3 ≠ 0 := by
  nlinarith [sq_nonneg (s.val-1/2)]

lemma inv_rot {n : ℕ} (s : I) (p : P n) : unrot s (rot s p) = p := by
  have := det s
  rcases p with ⟨x,w,y,z,v⟩; simp [unrot,rot]; constructor <;> [skip; constructor] <;> field_simp <;> ring

lemma rot_inv {n : ℕ} (s : I) (p : P n) : rot s (unrot s p) = p := by
  have := det s
  rcases p with ⟨x,w,y,z,v⟩; simp [unrot,rot]; constructor <;> [skip; constructor] <;> field_simp <;> ring

/-- At infinity use the compact image of the entire inverse family. -/
lemma cont_rot (n : ℕ) :
    Continuous (fun p : I × OnePoint (P n) => OnePoint.map (rot p.1) p.2) := by
  let f := fun p : I × OnePoint (P n) => OnePoint.map (rot p.1) p.2
  let i := Prod.map (id : I → I) (@OnePoint.some (P n))
  have hi : IsOpenEmbedding i := (Homeomorph.refl I).isOpenEmbedding.prodMap
    OnePoint.isOpenEmbedding_coe
  let g := fun p : I × P n => (p.1, OnePoint.some (unrot p.1 p.2))
  have hg : Continuous g := continuous_fst.prodMk (OnePoint.continuous_coe.comp
    (show Continuous (fun p : I × P n => unrot p.1 p.2) by
      unfold unrot; dsimp; fun_prop (disch := intro p; exact det p.1)))
  apply continuous_def.mpr
  intro U hU
  by_cases hu : ∞ ∈ U
  · apply isClosed_compl_iff.mp
    have e : (f ⁻¹' U)ᶜ = g '' (Set.univ ×ˢ (OnePoint.some ⁻¹' Uᶜ)) := by
      ext ⟨s,p⟩
      constructor
      · cases p using OnePoint.rec with
        | infty => exact fun h => (h hu).elim
        | coe p =>
          intro h
          exact ⟨(s,rot s p),⟨trivial,h⟩,by simp [g,inv_rot]⟩
      · rintro ⟨⟨t,q⟩,⟨_,h⟩,he⟩
        rw [← he]
        change OnePoint.some (rot t (unrot t q)) ∉ U
        rw [rot_inv]; exact h
    rw [e]
    exact ((isCompact_univ.prod ((OnePoint.isOpen_iff_of_mem hu).mp hU).2).image hg).isClosed
  · have e : f ⁻¹' U = i '' ((fun p : I × P n => OnePoint.some (rot p.1 p.2)) ⁻¹' U) := by
      ext ⟨s,p⟩
      constructor
      · cases p using OnePoint.rec with
        | infty => exact fun h => (hu h).elim
        | coe p => exact fun h => ⟨(s,p),h,rfl⟩
      · rintro ⟨⟨t,q⟩,h,he⟩
        rw [← he]; exact h
    rw [e]
    exact hi.isOpenMap _ (hU.preimage (OnePoint.continuous_coe.comp
      (show Continuous (fun p : I × P n => rot p.1 p.2) by unfold rot; fun_prop)))

def den (t : I) := t.val*(1-t.val)+|2*t.val-1|

lemma den_pos (t : I) : 0 < den t := by
  have h := mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)
  by_cases e : 2*t.val-1 = 0
  · unfold den; rw [show t.val = 1/2 by linarith]; norm_num
  exact add_pos_of_nonneg_of_pos h (abs_pos.mpr e)

def coord (t : I) : I :=
  ⟨((2*t.val-1)/den t+1)/2, by
    have h := mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)
    have k : |(2*t.val-1)/den t| ≤ 1 := by
      rw [abs_div,abs_of_pos (den_pos t),div_le_iff₀ (den_pos t)]
      unfold den; linarith
    obtain ⟨a,b⟩ := abs_le.mp k
    constructor <;> linarith⟩

lemma coord_par {t : I} (h : ¬edge t) : coord t = par (chart t) := by
  have l : 0 < t.val := lt_of_le_of_ne t.property.1 (fun e => h (.inl (Subtype.ext e.symm)))
  have r : t.val < 1 := lt_of_le_of_ne t.property.2 (fun e => h (.inr (Subtype.ext e)))
  have hp := mul_pos l (sub_pos.mpr r)
  apply Subtype.ext
  change ((2*t.val-1)/den t+1)/2 = (((orderIsoIooNegOneOne ℝ) (chart t)).val+1)/2
  have formula (x : ℝ) : ((orderIsoIooNegOneOne ℝ) x).val = x/(1+|x|) := by
    unfold orderIsoIooNegOneOne; rfl
  rw [formula,chart,abs_div,abs_of_pos hp]
  unfold den
  rw [div_div, mul_add, mul_one, mul_div_cancel₀ _ hp.ne']

def changeTime (s t : I) : I :=
  ⟨(1-s.val)*t.val+s.val*(coord t).val,by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) t.property.1)
        (mul_nonneg s.property.1 (coord t).property.1)
    · nlinarith [mul_le_mul_of_nonneg_left t.property.2 (sub_nonneg.mpr s.property.2),
        mul_le_mul_of_nonneg_left (coord t).property.2 s.property.1]⟩

lemma edge_change (s t : I) (h : edge t) : edge (changeTime s t) := by
  rcases h with rfl|rfl
  · left; ext; norm_num [changeTime,coord,den]
  · right; ext; norm_num [changeTime,coord,den]

lemma change_cont : Continuous (fun p : I × I => changeTime p.1 p.2) := by
  have hc : Continuous coord := by
    unfold coord
    have hd : Continuous den := by unfold den; fun_prop
    fun_prop (disch := intro x; exact (den_pos x).ne')
  exact ((continuous_const.sub continuous_fst.subtype_val).mul continuous_snd.subtype_val |>.add
    (continuous_fst.subtype_val.mul (hc.comp continuous_snd).subtype_val)).subtype_mk _

open private compactifyOpen from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels

lemma quotient_coordinates (n : ℕ) :
    ∃ q : Q n → OnePoint (P n), Continuous q ∧ (∀ p, q (inc n p) = OnePoint.some p) ∧
      ∀ p, face p → q p = ∞ := by
  obtain ⟨e,h,h'⟩ := compactifyOpen _ (inc_open n) face (face_iff n) (0,0,∞)
    (Or.inr (Or.inr rfl))
  refine ⟨_,e.continuous.comp continuous_quot_mk,h',?_⟩
  intro p hp
  exact (congrArg e (Quot.sound ⟨hp,Or.inr (Or.inr rfl)⟩)).trans h

variable {X Y : BasedSpace.{0}} {n : ℕ}

/-- Properness keeps the quotient map closed after taking the product with X. -/
lemma descend (q : Q n → OnePoint (P n)) (hq : Continuous q)
    (hi : ∀ p, q (inc n p) = OnePoint.some p)
    (hb : ∀ p, face p → q p = ∞)
    (g : Q n × X → Y) (hg : Continuous g) (h : ∀ p, face p → ∀ x, g (p,x) = Y.point) :
    ∃ G : OnePoint (P n) × X → Y, Continuous G ∧ (∀ p x, G (q p,x) = g (p,x)) ∧
      ∀ x, G (∞,x) = Y.point := by
  let f : OnePoint (P n) → Q n := OnePoint.rec (0,0,∞) (inc n)
  have hf (p) : q (f p) = p := by
    cases p using OnePoint.rec with
    | infty => exact hb _ (.inr (.inr rfl))
    | coe p => exact hi p
  let G := fun z : OnePoint (P n) × X => g (f z.1,z.2)
  have eg (p x) : G (q p,x) = g (p,x) := by
    by_cases e : face p
    · rw [hb _ e,h _ e]
      exact h _ (.inr (.inr rfl)) x
    obtain ⟨a,rfl⟩ := not_not.mp (mt (face_iff n p).mpr e)
    rw [hi]; rfl
  refine ⟨G,?_,eg,fun x => h _ (.inr (.inr rfl)) x⟩
  have hh := hq.isProperMap.prodMap (isProperMap_id (X := ↥X))
  apply (hh.isClosedMap.isQuotientMap hh.continuous (by
    rintro ⟨p,x⟩; exact ⟨(f p,x),Prod.ext (hf p) rfl⟩)).continuous_iff.mpr
  exact hg.congr (fun z => (eg z.1 z.2).symm)

abbrev twice (X : BasedSpace.{0}) := suspension (suspension X)
def mk (t u : I) (x : X) : twice X := suspMk _ t (suspMk _ u x)

lemma mk_surj (x : twice X) : ∃ t u a, x = mk (X := X) t u a := by
  obtain ⟨⟨t,p⟩,rfl⟩ := (show Function.Surjective (fun p : I × suspension X =>
    suspMk _ p.1 p.2) from isQuotientMap_quot_mk.surjective) x
  obtain ⟨⟨u,a⟩,rfl⟩ := (show Function.Surjective (fun p : I × X =>
    suspMk _ p.1 p.2) from isQuotientMap_quot_mk.surjective) p
  exact ⟨_,_,_,rfl⟩

lemma mk_pt {t u : I} {x : X} (h : edge t ∨ edge u ∨ x = X.point) :
    mk (X := X) t u x = (twice X).point := by
  apply suspMk_eq_point
  rcases h with (h|h)|h
  · exact .inl h
  · exact .inr (.inl h)
  right; right; apply suspMk_eq_point; unfold edge at h; tauto

lemma double_htpy (f g : BasedMap (twice X) Y)
    (H : I → I → I → X → Y)
    (hc : Continuous (fun p : I × I × I × X => H p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hb : ∀ s t u x, edge t ∨ edge u ∨ x = X.point → H s t u x = Y.point)
    (h0 : ∀ t u x, H 0 t u x = f (mk t u x))
    (h1 : ∀ t u x, H 1 t u x = g (mk t u x)) :
    f.hom.HomotopicRel g.hom {(twice X).point} := by
  let L (s t : I) : BasedMap (suspension X) Y :=
    suspDesc ⟨fun p => H s t p.1 p.2,
      hc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))⟩ (by
        intro p h; apply hb; unfold edge; tauto)
  have hl : Continuous (fun p : (I × I) × suspension X => L p.1.1 p.1.2 p.2) := by
    apply (show IsQuotientMap (fun p : I × X => suspMk X p.1 p.2) from
      isQuotientMap_quot_mk).continuous_lift_prod_right
    exact hc.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  let M (s : I) : BasedMap (twice X) Y :=
    suspDesc ⟨fun p => L s p.1 p.2, hl.comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)⟩ (by
        rintro ⟨t,p⟩ h
        rcases h with h|h|h
        · obtain ⟨⟨u,x⟩,rfl⟩ := (show Function.Surjective (fun p : I × X =>
            suspMk X p.1 p.2) from isQuotientMap_quot_mk.surjective) p
          exact hb s t u x (.inl (.inl h))
        · obtain ⟨⟨u,x⟩,rfl⟩ := (show Function.Surjective (fun p : I × X =>
            suspMk X p.1 p.2) from isQuotientMap_quot_mk.surjective) p
          exact hb s t u x (.inl (.inr h))
        · change p = _ at h; subst p; exact (L s t).point_eq)
  refine ⟨{ toFun := fun p => M p.1 p.2
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · apply (show IsQuotientMap (fun p : I × suspension X => suspMk _ p.1 p.2) from
      isQuotientMap_quot_mk).continuous_lift_prod_right
    exact hl.comp ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd)
  · intro p; obtain ⟨t,u,x,rfl⟩ := mk_surj p; exact h0 t u x
  · intro p; obtain ⟨t,u,x,rfl⟩ := mk_surj p; exact h1 t u x
  · rintro s x (rfl : x = (twice X).point)
    exact (M s).point_eq.trans f.point_eq.symm

open private intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private compactlyGenerated_interval_prod continuous_from_kification_id from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

abbrev asMap {m : ℕ} (g : loops A m) : BasedMap (compactify (V m)) (A.level m) := g

lemma eval_cont (A : Utower) (m : ℕ) :
    Continuous (fun p : loops A m × OnePoint (V m) => asMap p.1 p.2) := by
  let S := compactify (V m)
  let Y := A.level m
  let t := induced (@BasedMap.hom S Y) (inferInstance : TopologicalSpace C(S,Y))
  have h : Continuous (fun g : loops A m => (asMap g).hom) :=
    continuous_induced_rng.mp (@continuous_from_kification_id.{0} (BasedMap S Y) t)
  let : LocallyCompactSpace S := inferInstanceAs (LocallyCompactSpace (OnePoint (V m)))
  exact (h.comp continuous_fst).eval continuous_snd

lemma loop_cont {B : Type} [TopologicalSpace B] [UCompactlyGeneratedSpace.{0} B]
    {m : ℕ} (g : B → loops A m)
    (h : Continuous (fun p : B × OnePoint (V m) => asMap (g p.1) p.2)) : Continuous g := by
  let S := compactify (V m)
  let Y := A.level m
  let t := induced (@BasedMap.hom S Y) (inferInstance : TopologicalSpace C(S,Y))
  exact @intoK.{0} B (BasedMap S Y) _ t _ g (continuous_induced_rng.mpr
    (ContinuousMap.continuous_of_continuous_uncurry (fun b => (asMap (g b)).hom) h))

lemma eval_ext {m : ℕ} {f g : loops A m} (h : ∀ v, ev f v = ev g v) : f = g := by
  apply BasedMap.ext (X := compactify (V m)) (Y := A.level m)
  intro v
  cases v using OnePoint.rec with
  | infty => exact (asMap f).point_eq.trans (asMap g).point_eq.symm
  | coe v => exact h v

set_option maxHeartbeats 1200000 in
/-- Reparameterize both intervals and rotate the compactified coordinates together. -/
lemma compare (hx : IsCGWH X) (f g : BasedMap (twice X) (loops A (n+1+1)))
    (he : ∀ t u, ¬edge t → ¬edge u → ∀ (x : X) (y z : ℝ) (v : V n),
      ev (g (mk t u x)) (prepend y (prepend z v)) =
        ev (f (mk (par z) (par (chart t)) x)) (prepend y (prepend (chart u) v))) :
    f.hom.HomotopicRel g.hom {(twice X).point} := by
  obtain ⟨q,hq,hi,hb⟩ := quotient_coordinates n
  let val := fun p : Q n × X => asMap (f (mk p.1.1 p.1.2.1 p.2)) p.1.2.2
  have hv : Continuous val := by
    apply (eval_cont A _).comp (f := fun p : Q n × X =>
      (f (mk p.1.1 p.1.2.1 p.2), p.1.2.2))
    exact (f.hom.continuous.comp ((continuous_suspMk _).comp
      (continuous_fst.fst.prodMk ((continuous_suspMk X).comp
        (continuous_fst.snd.fst.prodMk continuous_snd))))).prodMk continuous_fst.snd.snd
  have vp (t u : I) (v : OnePoint (V (n+1+1))) (x : X)
      (h : edge t ∨ edge u ∨ x = X.point) :
      val ((t,u,v),x) = (A.level _).point := by
    change asMap (f (mk t u x)) v = _
    rw [mk_pt h,f.point_eq]; rfl
  have vb (p : Q n) (h : face p) (x : X) : val (p,x) = (A.level _).point := by
    rcases h with h|h|h
    · exact vp _ _ _ _ (.inl h)
    · exact vp _ _ _ _ (.inr (.inl h))
    · change asMap (f _) p.2.2 = _
      rw [h]; exact (asMap (f _)).point_eq
  obtain ⟨G,hG,Gq,Ginf⟩ := descend (Y := A.level (n+1+1)) q hq hi hb val hv vb
  have Gpt (p) : G (p,X.point) = (A.level _).point := by
    cases p using OnePoint.rec with
    | infty => exact Ginf _
    | coe p => rw [← hi,Gq]; exact vp _ _ _ _ (.inr (.inr rfl))
  let B := I × I × I × X
  let arg := fun p : B × OnePoint (V (n+1+1)) =>
    (changeTime p.1.1 p.1.2.1,changeTime p.1.1 p.1.2.2.1,p.2)
  have ha : Continuous arg :=
    (change_cont.comp (continuous_fst.fst.prodMk continuous_fst.snd.fst)).prodMk
      ((change_cont.comp (continuous_fst.fst.prodMk continuous_fst.snd.snd.fst)).prodMk
        continuous_snd)
  let L := fun p : B × OnePoint (V (n+1+1)) =>
    G (OnePoint.map (rot p.1.1) (q (arg p)),p.1.2.2.2)
  have hl : Continuous L := hG.comp (((cont_rot n).comp
    (continuous_fst.fst.prodMk (hq.comp ha))).prodMk continuous_fst.snd.snd.snd)
  let H : B → loops A (n+1+1) := fun b =>
    (show BasedMap (compactify (V (n+1+1))) (A.level (n+1+1)) from
      ⟨⟨fun v => L (b,v), hl.comp (continuous_const.prodMk continuous_id)⟩, by
        change G (OnePoint.map _ (q (_,_,∞)),_) = _
        rw [hb _ (.inr (.inr rfl)),OnePoint.map_infty,Ginf]⟩)
  let : UCompactlyGeneratedSpace.{0} X := hx.1
  let : UCompactlyGeneratedSpace.{0} (I × X) := compactlyGenerated_interval_prod
  let : UCompactlyGeneratedSpace.{0} (I × I × X) := compactlyGenerated_interval_prod
  let : UCompactlyGeneratedSpace.{0} B := compactlyGenerated_interval_prod
  have hc : Continuous H := loop_cont H hl
  have Hpt (s t u : I) (x : X) (h : edge t ∨ edge u ∨ x = X.point) :
      H (s,t,u,x) = (loops A _).point := by
    apply eval_ext
    intro v
    change G (OnePoint.map (rot s) (q (changeTime s t,changeTime s u,OnePoint.some v)),x) = _
    rcases h with h|h|rfl
    · rw [hb _ (.inl (edge_change _ _ h)),OnePoint.map_infty,Ginf]; rfl
    · rw [hb _ (.inr (.inl (edge_change _ _ h))),OnePoint.map_infty,Ginf]; rfl
    · rw [Gpt]; rfl
  refine double_htpy f g (fun s t u x => H (s,t,u,x)) hc Hpt ?_ ?_
  · intro t u x
    apply eval_ext
    intro v
    change G (OnePoint.map (rot 0) (q (changeTime 0 t,changeTime 0 u,OnePoint.some v)),x) = _
    have e (t : I) : changeTime 0 t = t := by ext; simp [changeTime]
    have er : @rot n 0 = id := by funext p; simp [rot]
    rw [e,e,er,OnePoint.map_id,id_eq,Gq]; rfl
  · intro t u x
    by_cases h : edge t ∨ edge u ∨ x = X.point
    · rw [Hpt _ _ _ _ h,mk_pt h,g.point_eq]
    push Not at h
    apply eval_ext
    intro v
    obtain ⟨⟨y,v⟩,rfl⟩ := (splitHead (n+1)).surjective v
    obtain ⟨⟨z,v⟩,rfl⟩ := (splitHead n).surjective v
    change G (OnePoint.map (rot 1) (q (changeTime 1 t,changeTime 1 u,
      OnePoint.some (prepend y (prepend z v)))),x) = _
    have e (t : I) : changeTime 1 t = coord t := by ext; simp [changeTime]
    rw [e,e,coord_par h.1,coord_par h.2.1,show q (par (chart t),par (chart u),OnePoint.some (prepend y (prepend z v))) = _ from hi (chart t,chart u,y,z,v),OnePoint.map_some]
    rw [show rot 1 (chart t,chart u,y,z,v) = (z,chart t,y,chart u,v) by simp [rot],← hi,Gq]
    exact (he t u h.1 h.2.1 x y z v).symm

variable (D : Data)

def K (r : ℕ) : BasedMap (D.A.level r) (D.F.obj.stage (2*r)) :=
  (D.k r).comp (tr (D.h r).1.symm)

def odd (r : ℕ) : BasedMap (suspension (D.A.level r)) (D.F.obj.stage (2*r+1)) :=
  (D.F.obj.structureMap (2*r)).comp (suspMap (K D r))

def twiceStep (r : ℕ) : BasedMap (twice (D.A.level r)) (D.F.obj.stage (2*(r+1))) :=
  (D.F.obj.structureMap (2*r+1)).comp (suspMap (odd D r))

lemma step_par (m : ℕ) (a b : ℝ) (x : D.F.obj.stage m) (v : V m) :
    ev (tr (D.e (m+1)) (D.F.obj.structureMap m (suspMk _ (par a) x))) (prepend b v) =
      ThomRingSpec.shift D.R m ⟨a,b⟩ (ev (tr (D.e m) x) v) := by
  have h : 2*(par a).val - 1 ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [par_val]; exact ((orderIsoIooNegOneOne ℝ) a).property
  have e : (⟨2*(par a).val-1,h⟩ : Set.Ioo (-1 : ℝ) 1) = orderIsoIooNegOneOne ℝ a :=
    Subtype.ext (par_val a)
  rw [D.step m _ h,e,OrderIso.symm_apply_apply]

lemma cancel_tr {Z : BasedSpace.{0}} (e : Y = Z) (f g : BasedMap X Y)
    (h : ((tr e).comp f).hom.HomotopicRel ((tr e).comp g).hom {X.point}) :
    f.hom.HomotopicRel g.hom {X.point} := by
  subst Z
  exact h

lemma compare_step (r : ℕ) :
    ((K D (r+1)).comp (D.d r)).hom.HomotopicRel (twiceStep D r).hom
      {(twice (D.A.level r)).point} := by
  apply cancel_tr (D.e (2*r+1+1))
  apply ContinuousMap.HomotopicRel.symm
  apply compare (D.A.cg r)
  intro t u ht hu x y z v
  change ev (tr (D.e (2*(r+1))) (D.k (r+1) (tr (D.h (r+1)).1.symm
    (D.d r (suspMk _ t (suspMk _ u x)))))) (prepend y (prepend z v)) =
    ev (tr (D.e (2*r+1+1)) (D.F.obj.structureMap (2*r+1) (suspMk _ (par z)
      (D.F.obj.structureMap (2*r) (suspMk _ (par (chart t))
        (D.k r (tr (D.h r).1.symm x))))))) (prepend y (prepend (chart u) v))
  erw [D.hd r t u (fun h => ht (.inl h)) (fun h => ht (.inr h))
    (fun h => hu (.inl h)) (fun h => hu (.inr h)) x,D.eval_k,step_par,step_par,D.eval_k]
  exact (next_mul D.R r y z v ⟨chart t,chart u⟩ x).trans (D.R.id _ _)

lemma pre_heq {Z : BasedSpace.{0}} (e : X = Y) (f : BasedMap Y Z) :
    HEq (f.comp (tr e)) f := by subst Y; rfl

lemma square {X' Y' B C : BasedSpace.{0}} (ex : X = X') (ey : Y = Y')
    {d : BasedMap (suspension X) Y} {d' : BasedMap (suspension X') Y'}
    {f : BasedMap X B} {f' : BasedMap X' B}
    {g : BasedMap Y C} {g' : BasedMap Y' C} (p : BasedMap (suspension B) C)
    (ed : HEq d d') (ef : HEq f f') (eg : HEq g g')
    (h : (g'.comp d').hom.HomotopicRel (p.comp (suspMap f')).hom {(suspension X').point}) :
    (g.comp d).hom.HomotopicRel (p.comp (suspMap f)).hom {(suspension X).point} := by
  subst X' Y'
  rw [eq_of_heq ed,eq_of_heq ef,eq_of_heq eg]; exact h

lemma parity (m : ℕ) : (∃ r, m = 2*r) ∨ (∃ r, m = 2*r+1) := by
  by_cases e : m % 2 = 0
  · exact .inl ⟨m/2,by omega⟩
  · exact .inr ⟨m/2,by omega⟩

lemma stages : ∃ f : ∀ m, BasedMap (D.E.obj.stage m) (D.F.obj.stage m),
    (∀ r, f (2*r) = D.k r) ∧ (∀ r, HEq (f (2*r+1)) (odd D r)) := by
  have aux (m : ℕ) : ∃ f : BasedMap (D.E.obj.stage m) (D.F.obj.stage m),
      (∀ r, m = 2*r → HEq f (D.k r)) ∧ (∀ r, m = 2*r+1 → HEq f (odd D r)) := by
    rcases parity m with ⟨r,rfl⟩|⟨r,rfl⟩
    · refine ⟨D.k r,?_,by intros; omega⟩
      intro a h; obtain rfl : r = a := by omega
      rfl
    · refine ⟨(odd D r).comp (tr (D.h r).2.1),by intros; omega,?_⟩
      intro a h; obtain rfl : r = a := by omega
      exact pre_heq _ _
  choose f hf using aux
  exact ⟨f,fun r => eq_of_heq ((hf _).1 r rfl),fun r => (hf _).2 r rfl⟩

theorem result : ComplexThomTransitionSpec.result := by
  intro D
  obtain ⟨f,hk,ho⟩ := stages D
  have he (r) : HEq (f (2*r)) (K D r) := by
    rw [hk]; exact (pre_heq _ _).symm
  refine ⟨f,hk,?_⟩
  intro m
  rcases parity m with ⟨r,rfl⟩|⟨r,rfl⟩
  · apply square (D.h r).1 (D.h r).2.1 _ (D.h r).2.2.1 (he r) (ho r)
    exact ContinuousMap.HomotopicRel.refl _
  · exact square (D.h r).2.1 (D.h (r+1)).1 _ (D.h r).2.2.2 (ho r) (he (r+1))
      (compare_step D r)

end IndexGeometry.TOP05.ComplexThomTransition
