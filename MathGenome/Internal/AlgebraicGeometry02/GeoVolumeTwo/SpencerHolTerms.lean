import Mathlib.LinearAlgebra.ExteriorPower.Basis
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SpencerHolTerms
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopAnalytic

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace GeoVolumeTwo.SpencerHolTerms
open AnalyticD
set_option backward.isDefEq.respectTransparency false
variable {T : TopCat.{0}} {O : Functions T} {U V W : Opens T} {q : ℕ}

lemma rr (h : V ≤ U) (k : W ≤ V) (f : R O U) :
    restrict O.F k (restrict O.F h f) = restrict O.F (k.trans h) f := by
  unfold restrict
  rw [← ModuleCat.comp_apply, ← O.F.obj.map_comp]
  rfl

lemma ri (f : R O U) : restrict O.F (le_refl U) f = f := by
  change O.F.obj.map (𝟙 (op U)) f = _
  rw [O.F.obj.map_id]
  rfl

lemma vfCut (h : V ≤ U) {A : P O U} (a : VectorField A) : VectorField (cut h A) :=
  ⟨fun W k => a.1 W (k.trans h),fun W k => a.2 W (k.trans h)⟩

/-- Local alternating covariant tensors, tested only on derivations. -/
structure Form (O : Functions T) (q : ℕ) (U : Opens T) where
  val : ∀ V : Set.Iic U, (Fin q → P O V.val) → R O V.val
  res : ∀ V (h : V ≤ U) W (k : W ≤ V) v, (∀ i, VectorField (v i)) →
    restrict O.F k (val ⟨V,h⟩ v) = val ⟨W,k.trans h⟩ (fun i => cut k (v i))
  alt : ∀ V v, (∀ i, VectorField (v i)) → ∀ i j, i ≠ j → v i = v j → val V v = 0
  add : ∀ V v, (∀ i, VectorField (v i)) → ∀ i A, VectorField A →
    val V (Function.update v i (v i + A)) = val V v + val V (Function.update v i A)
  bal : ∀ V v, (∀ i, VectorField (v i)) → ∀ i f,
    val V (Function.update v i (times O f * v i)) = O.mul f (val V v)

def Form.down (a : Form O q U) (h : V ≤ U) : Form O q V where
  val W := a.val ⟨_,W.property.trans h⟩
  res W k := a.res W (k.trans h)
  alt W := a.alt ⟨_,W.property.trans h⟩
  add W := a.add ⟨_,W.property.trans h⟩
  bal W := a.bal ⟨_,W.property.trans h⟩

abbrev Raw (O : Functions T) (q : ℕ) (U : Opens T) :=
  ∀ V : Set.Iic U, Form O q V.val → R O V.val

def dropTo (h : V ≤ U) (s : Raw O q U) : Raw O q V :=
  fun W => s ⟨_,W.property.trans h⟩

def post (A : P O U) (s : Raw O q U) : Raw O q U := fun V a => A V (s V a)

def symb (v : Fin q → P O U) : Raw O q U :=
  fun V a => a.val ⟨V.val,le_refl V.val⟩ (fun i => cut V.property (v i))

inductive Generated : Raw O q U → Prop
  | zero : Generated 0
  | gen (v : Fin q → P O U) (hv : ∀ i, VectorField (v i)) : Generated (symb v)
  | add {s t} : Generated s → Generated t → Generated (s+t)
  | scale (c : ℂ) {s} : Generated s → Generated (c • s)
  | op (A : P O U) (ha : DifferentialOperator A) {s} : Generated s → Generated (post A s)

lemma Generated.down (C : Closed O) (h : V ≤ U) {s : Raw O q U} (hs : Generated s) :
    Generated (dropTo h s) := by
  induction hs with
  | zero => exact .zero
  | gen v hv => exact .gen (fun i => cut h (v i)) (fun i => vfCut h (hv i))
  | add _ _ a b => exact .add a b
  | scale c _ a => exact .scale c a
  | op A ha _ a => exact .op _ (C.res h A ha) a

def Consistent (s : Raw O q U) : Prop :=
  ∀ V (h : V ≤ U) W (k : W ≤ V) (a : Form O q V),
    restrict O.F k (s ⟨V,h⟩ a) = s ⟨W,k.trans h⟩ (a.down k)

lemma Generated.nat {s : Raw O q U} (hs : Generated s) : Consistent s := by
  induction hs with
  | zero => exact fun _ _ _ _ _ => map_zero _
  | gen v hv =>
    intro V h W k a
    exact a.res V le_rfl W k _ (fun i => vfCut h (hv i))
  | add _ _ a b =>
    intro V h W k t
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (a V h W k t) (b V h W k t))
  | scale c _ a =>
    intro V h W k t
    exact (map_smul _ c _).trans (congrArg (c • ·) (a V h W k t))
  | op A ha _ a =>
    intro V h W k t
    exact (ha.1 V h W k _).trans (congrArg _ (a V h W k t))

def LocalGen (s : Raw O q U) : Prop :=
  ∀ x ∈ U, ∃ V : Opens T, ∃ h : V ≤ U, x ∈ V ∧ Generated (dropTo h s)

variable (C : Closed O)
include C in
lemma LocalGen.down (h : V ≤ U) {s : Raw O q U} (hs : LocalGen s) : LocalGen (dropTo h s) := by
  intro x hx
  obtain ⟨W,k,w,g⟩ := hs x (h hx)
  exact ⟨V ⊓ W,inf_le_left,⟨hx,w⟩,g.down C (show V ⊓ W ≤ W from inf_le_right)⟩


def sections (_C : Closed O) (q : ℕ) (U : Opens T) : Submodule ℂ (Raw O q U) where
  carrier := {s | Consistent s ∧ LocalGen s}
  zero_mem' := ⟨Generated.zero.nat, fun _ hx => ⟨U,le_rfl,hx,.zero⟩⟩
  add_mem' := by
    rintro s t ⟨a,b⟩ ⟨c,d⟩
    constructor
    · intro V h W k u
      exact (map_add _ _ _).trans (congrArg₂ (· + ·) (a V h W k u) (c V h W k u))
    · intro x hx
      obtain ⟨V,h,v,g⟩ := b x hx
      obtain ⟨W,k,w,l⟩ := d x hx
      exact ⟨V ⊓ W,inf_le_left.trans h,⟨v,w⟩,.add
        (g.down _C (show V ⊓ W ≤ V from inf_le_left))
        (l.down _C (show V ⊓ W ≤ W from inf_le_right))⟩
  smul_mem' := by
    rintro c s ⟨a,b⟩
    constructor
    · intro V h W k u
      exact (map_smul _ c _).trans (congrArg (c • ·) (a V h W k u))
    · intro x hx
      obtain ⟨V,h,v,g⟩ := b x hx
      exact ⟨V,h,v,.scale c g⟩

def downMap (h : V ≤ U) : sections C q U →ₗ[ℂ] sections C q V where
  toFun s := ⟨dropTo h s.val, fun W k => s.property.1 W (k.trans h),s.property.2.down C h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pre (q : ℕ) : TopCat.Presheaf Vec T where
  obj U := ModuleCat.of ℂ (sections C q U.unop)
  map f := ModuleCat.ofHom (downMap C (leOfHom f.unop))
  map_id _ := rfl
  map_comp _ _ := rfl

section Glue
variable {C} {ι : Type} {D : ι → Opens T} (s : ∀ i, sections C q (D i))
  (hs : TopCat.Presheaf.IsCompatible (pre C q) D s)
include hs
lemma overlap (i j : ι) (h : V ≤ D i) (k : V ≤ D j) (a : Form O q V) :
    (s i).val ⟨V,h⟩ a = (s j).val ⟨V,k⟩ a :=
  congrArg (fun t : sections C q (D i ⊓ D j) => t.val ⟨V,le_inf h k⟩ a) (hs i j)

omit hs in
def part (a : Form O q V) (i : ι) : R O (V ⊓ D i) :=
  (s i).val ⟨V ⊓ D i,show V ⊓ D i ≤ D i from inf_le_right⟩ (a.down inf_le_left)

omit hs in
lemma part_down (a : Form O q V) (i : ι) (k : W ≤ V ⊓ D i) :
    restrict O.F k (part s a i) =
      (s i).val ⟨W,k.trans inf_le_right⟩ (a.down (k.trans inf_le_left)) :=
  (s i).property.1 _ inf_le_right _ k _

omit hs in
lemma covers (h : V ≤ iSup D) : V ≤ ⨆ i, V ⊓ D i := by
  intro x hx
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (h hx)
  exact Opens.mem_iSup.mpr ⟨i,hx,hi⟩

lemma assemble (h : V ≤ iSup D) (a : Form O q V) :
    ∃ t : R O V, ∀ i, restrict O.F (show V ⊓ D i ≤ V from inf_le_left) t = part s a i := by
  have hc : TopCat.Presheaf.IsCompatible O.F.obj (fun i => V ⊓ D i) (part s a) := by
    intro i j
    let L := (V ⊓ D i) ⊓ (V ⊓ D j)
    have p : L ≤ V ⊓ D i := inf_le_left
    have r : L ≤ V ⊓ D j := inf_le_right
    change restrict O.F p (part s a i) = restrict O.F r (part s a j)
    rw [part_down,part_down]
    exact overlap s hs i j _ _ _
  exact (O.F.existsUnique_gluing' (fun i => V ⊓ D i) V (fun _ => homOfLE inf_le_left)
    (covers h) (part s a) hc).exists

def assembled (hs : TopCat.Presheaf.IsCompatible (pre C q) D s) : Raw O q (iSup D) :=
  fun V a => (assemble s hs V.property a).choose

lemma assembled_down (h : V ≤ iSup D) (a : Form O q V) (i : ι) (k : W ≤ V) (l : W ≤ D i) :
    restrict O.F k (assembled s hs ⟨V,h⟩ a) = (s i).val ⟨W,l⟩ (a.down k) := by
  have e : restrict O.F (show V ⊓ D i ≤ V from inf_le_left) (assembled s hs ⟨V,h⟩ a) =
      part s a i := (assemble s hs h a).choose_spec i
  have r := part_down s a i (le_inf k l)
  rw [← e,rr] at r
  exact r

lemma assembled_eq (i : ι) : dropTo (le_iSup D i) (assembled s hs) = (s i).val := by
  funext V a
  have e := assembled_down s hs (V.property.trans (le_iSup D i)) a i (le_refl V.val) V.property
  rw [ri] at e
  exact e

lemma assembled_mem : assembled s hs ∈ sections C q (iSup D) := by
  constructor
  · intro V h W k a
    apply O.F.eq_of_locally_eq' (fun i => W ⊓ D i) W (fun _ => homOfLE inf_le_left)
      (covers (k.trans h))
    intro i
    have p : W ⊓ D i ≤ W := inf_le_left
    have r : W ⊓ D i ≤ D i := inf_le_right
    change restrict O.F p (restrict O.F k _) = restrict O.F p _
    rw [rr,assembled_down s hs _ _ i _ r,assembled_down s hs _ _ i _ r]
    rfl
  · intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
    have g : LocalGen (dropTo (le_iSup D i) (assembled s hs)) := by
      rw [assembled_eq]
      exact (s i).property.2
    obtain ⟨V,k,v,l⟩ := g x hi
    exact ⟨V,k.trans (le_iSup D i),v,l⟩
end Glue

def bundle (q : ℕ) : Sh T := by
  refine ⟨pre C q,?_⟩
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι D s hs
  let f : ∀ i, sections C q (D i) := s
  refine ⟨⟨assembled f hs,assembled_mem f hs⟩,fun i => Subtype.ext (assembled_eq f hs i),?_⟩
  intro g hg
  let t : sections C q (iSup D) := g
  apply Subtype.ext
  funext V a
  change t.val V a = assembled f hs V a
  apply O.F.eq_of_locally_eq' (fun i => V.val ⊓ D i) V.val (fun _ => homOfLE inf_le_left)
    (covers V.property)
  intro i
  have p : V.val ⊓ D i ≤ V.val := inf_le_left
  have r : V.val ⊓ D i ≤ D i := inf_le_right
  change restrict O.F p (t.val V a) = restrict O.F p (assembled f hs V a)
  rw [t.property.1 _ V.property _ p,assembled_down f hs _ _ i _ r]
  exact congrArg (fun z : sections C q (D i) => z.val ⟨_,r⟩ (a.down p)) (hg i)


def applyOp (A : P O U) (ha : DifferentialOperator A) :
    Module.End ℂ (sections C q U) where
  toFun s := by
    refine ⟨post A s.val,?_,?_⟩
    · intro V h W k t
      exact (ha.1 V h W k _).trans (congrArg _ (s.property.1 V h W k t))
    · intro x hx
      obtain ⟨V,h,v,g⟩ := s.property.2 x hx
      exact ⟨V,h,v,.op _ (C.res h A ha) g⟩
  map_add' s t := Subtype.ext (funext fun V => funext fun a => map_add (A V) _ _)
  map_smul' c s := Subtype.ext (funext fun V => funext fun a => map_smul (A V) c _)

def mult (q : ℕ) (U : Opens T) : R O U →ₗ[ℂ] Module.End ℂ (sections C q U) where
  toFun f := applyOp C _ (C.fn f)
  map_add' f g := by
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext V a
    change O.mul (restrict O.F V.property (f+g)) (s.val V a) =
      O.mul (restrict O.F V.property f) (s.val V a) + O.mul (restrict O.F V.property g) (s.val V a)
    apply O.faithful
    rw [map_add,map_add,O.product,O.product,O.product,map_add,add_mul]
  map_smul' c f := by
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext V a
    change O.mul (restrict O.F V.property (c • f)) (s.val V a) =
      c • O.mul (restrict O.F V.property f) (s.val V a)
    apply O.faithful
    rw [map_smul,map_smul,O.product,O.product,map_smul,smul_mul_assoc]

lemma resmul (h : V ≤ U) (f g : R O U) :
    restrict O.F h (O.mul f g) = O.mul (restrict O.F h f) (restrict O.F h g) := by
  apply O.faithful
  funext x
  rw [O.natural,O.product,O.product,Pi.mul_apply,Pi.mul_apply,O.natural,O.natural]

def baseModule (q : ℕ) : OModule O where
  F := bundle C q
  mul := mult C q _
  unit U := by
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext V a
    let t := (show sections C q U from s).val V a
    change O.mul (restrict O.F V.property (O.one U)) t = t
    apply O.faithful
    funext x
    rw [O.product,Pi.mul_apply,O.natural,O.unit,Pi.one_apply,one_mul]
  product {U} f g := by
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext V a
    let t := (show sections C q U from s).val V a
    change O.mul (restrict O.F V.property (O.mul f g)) t =
      O.mul (restrict O.F V.property f) (O.mul (restrict O.F V.property g) t)
    apply O.faithful
    rw [resmul,O.product,O.product,O.product,O.product,mul_assoc]
  natural {U V} h f s := by
    apply Subtype.ext
    funext W a
    let t := (show sections C q U from s).val ⟨_,W.property.trans h⟩ a
    change O.mul (restrict O.F (W.property.trans h) f) t =
      O.mul (restrict O.F W.property (restrict O.F h f)) t
    rw [rr]

open Classical in
def action (q : ℕ) (A : P O U) : Module.End ℂ (sections C q U) :=
  if ha : DifferentialOperator A then applyOp C A ha else 0

lemma action_eq (A : P O U) (ha : DifferentialOperator A) :
    action C q A = applyOp C A ha := dite_eq_left ha

def term (q : ℕ) : DModule O where
  toOModule := baseModule C q
  act := action C q
  outside A h := dite_eq_right h
  add A B ha hb := by
    rw [action_eq C _ (C.add A B ha hb),action_eq C _ ha,action_eq C _ hb]
    rfl
  comp A B ha hb := by
    rw [action_eq C _ (C.comp A B ha hb),action_eq C _ ha,action_eq C _ hb]
    rfl
  functions f := action_eq C _ (C.fn f)
  localAction h A ha s := by
    rw [action_eq C _ ha,action_eq C _ (C.res h A ha)]
    rfl

open Classical in
def wedge (v : Fin q → P O U) : S O (term C q) U :=
  if hv : ∀ i, VectorField (v i) then
    (⟨symb v,(Generated.gen v hv).nat,fun _ hx => ⟨U,le_rfl,hx,.gen v hv⟩⟩ : sections C q U)
  else 0

def raw (s : S O (term C q) U) : Raw O q U :=
  (show sections C q U from s).val

lemma raw_inj : Function.Injective (raw C (q := q) (U := U)) := fun _ _ e => Subtype.ext e

lemma raw_wedge {v : Fin q → P O U} (hv : ∀ i, VectorField (v i)) :
    raw C (wedge C v) = symb v := by rw [wedge,dite_eq_left hv]; rfl

lemma raw_act (A : P O U) (ha : DifferentialOperator A) (s : S O (term C q) U) :
    raw C ((term C q).act A s) = post A (raw C s) := by
  change raw C (action C q A s) = _
  rw [action_eq C _ ha]
  rfl

lemma natural (h : V ≤ U) (v : Fin q → P O U) (hv : ∀ i, VectorField (v i)) :
    rst O (term C q) h (wedge C v) = wedge C (fun i => cut h (v i)) := by
  apply raw_inj C
  change dropTo h (raw C (wedge C v)) = _
  rw [raw_wedge C hv,raw_wedge C (fun i => vfCut h (hv i))]
  rfl

lemma alternating (v : Fin q → P O U) (hv : ∀ i, VectorField (v i))
    (i j : Fin q) (ne : i ≠ j) (e : v i = v j) : wedge C v = 0 := by
  apply raw_inj C
  rw [raw_wedge C hv]
  funext V a
  exact a.alt ⟨V.val,le_refl V.val⟩ _ (fun l => vfCut V.property (hv l)) i j ne
    (congrArg (cut V.property) e)


lemma vfAdd {A B : P O U} (a : VectorField A) (b : VectorField B) : VectorField (A+B) := by
  constructor
  · intro V h W k f
    simp only [Pi.add_apply,LinearMap.add_apply,map_add,a.1 V h W k,b.1 V h W k]
  · intro V h f g
    simp only [Pi.add_apply,LinearMap.add_apply,a.2 V h,b.2 V h]
    apply O.faithful
    simp only [map_add,O.product,add_mul]
    abel

lemma vfMul (f : R O U) {A : P O U} (a : VectorField A) :
    VectorField (times O f * A) := by
  constructor
  · intro V h W k g
    change restrict O.F k (O.mul (restrict O.F h f) (A ⟨V,h⟩ g)) =
      O.mul (restrict O.F (k.trans h) f) _
    rw [resmul,rr,a.1 V h W k]
  · intro V h g l
    simp only [Pi.mul_apply,Module.End.mul_apply,times,a.2 V h,map_add]
    apply O.faithful
    simp only [map_add,O.product,mul_assoc]
    rw [mul_left_comm (O.ev V (restrict O.F h f)) (O.ev V g)]

lemma vfUpdate {v : Fin q → P O U} (hv : ∀ i, VectorField (v i)) (i : Fin q)
    {A : P O U} (a : VectorField A) : ∀ j, VectorField (Function.update v i A j) := by
  intro j
  by_cases e : j = i
  · subst j; simpa
  · rw [Function.update_of_ne e]; exact hv j

lemma cutUpdate (h : V ≤ U) (v : Fin q → P O U) (i : Fin q) (A : P O U) :
    (fun j => cut h (Function.update v i A j)) =
      Function.update (fun j => cut h (v j)) i (cut h A) := by
  funext j
  by_cases e : j = i
  · subst j; simp
  · simp [e]

lemma additive (v : Fin q → P O U) (hv : ∀ i, VectorField (v i)) (i : Fin q)
    (A : P O U) (a : VectorField A) :
    wedge C (Function.update v i (v i + A)) = wedge C v + wedge C (Function.update v i A) := by
  apply raw_inj C
  change _ = raw C (wedge C v) + raw C (wedge C (Function.update v i A))
  rw [raw_wedge C (vfUpdate hv i (vfAdd (hv i) a)),raw_wedge C hv,raw_wedge C (vfUpdate hv i a)]
  funext V t
  simp only [symb,Pi.add_apply,cutUpdate]
  exact t.add ⟨V.val,le_refl V.val⟩ _ (fun j => vfCut V.property (hv j)) i _ (vfCut V.property a)

lemma cutTimes (h : V ≤ U) (f : R O U) : cut h (times O f) = times O (restrict O.F h f) := by
  funext W
  unfold cut times
  rw [rr]

lemma balanced (v : Fin q → P O U) (hv : ∀ i, VectorField (v i)) (i : Fin q) (f : R O U) :
    wedge C (Function.update v i (times O f * v i)) = (term C q).act (times O f) (wedge C v) := by
  apply raw_inj C
  rw [raw_wedge C (vfUpdate hv i (vfMul f (hv i))),raw_act C _ (C.fn f),raw_wedge C hv]
  funext V t
  simp only [symb,post,cutUpdate]
  have e : cut V.property (times O f * v i) =
      times O (restrict O.F V.property f) * cut V.property (v i) :=
    congrArg (· * cut V.property (v i)) (cutTimes V.property f)
  rw [e]
  exact t.bal ⟨V.val,le_refl V.val⟩ _ (fun j => vfCut V.property (hv j)) i _

lemma resOne (h : V ≤ U) : restrict O.F h (O.one U) = O.one V := by
  apply O.faithful
  funext x
  rw [O.natural,O.unit,O.unit]
  rfl

def unitForm (O : Functions T) (U : Opens T) : Form O 0 U where
  val V _ := O.one V.val
  res _ _ _ k _ _ := resOne k
  alt _ _ _ i := Fin.elim0 i
  add _ _ _ i := Fin.elim0 i
  bal _ _ _ i := Fin.elim0 i

def aug (U : Opens T) : S O (term C 0) U →+ R O U where
  toFun s := raw C s ⟨U,le_refl U⟩ (unitForm O U)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma augLinear (A : P O U) (ha : DifferentialOperator A) (s : S O (term C 0) U) :
    aug C U ((term C 0).act A s) = ev O A (aug C U s) := by
  change raw C _ _ _ = _
  rw [raw_act C _ ha]
  rfl

lemma evaluate (A : P O U) (ha : DifferentialOperator A) :
    aug C U ((term C 0).act A (wedge C Fin.elim0)) = ev O A (O.one U) := by
  rw [augLinear C A ha]
  have e : aug C U (wedge C Fin.elim0) = O.one U := by
    change raw C (wedge C (U := U) Fin.elim0) ⟨U,le_refl U⟩ (unitForm O U) = _
    rw [raw_wedge C (fun i => Fin.elim0 i)]
    rfl
  rw [e]

lemma onto (U : Opens T) : Function.Surjective (aug C U) := by
  intro f
  refine ⟨_,(evaluate C _ (C.fn f)).trans ?_⟩
  change O.mul (restrict O.F (le_refl U) f) (O.one U) = f
  apply O.faithful
  rw [ri,O.product,O.unit,mul_one]

lemma augRestrict (h : V ≤ U) (s : S O (term C 0) U) :
    restrict O.F h (aug C U s) = aug C V (rst O (term C 0) h s) :=
  (show sections C 0 U from s).property.1 U le_rfl V h (unitForm O U)


section Dual
variable {p : ℕ}

/-- Precomposition by a local operation on forms. -/
def pull (F : ∀ U, Form O q U → Form O p U) (s : Raw O p U) : Raw O q U :=
  fun V a => s V (F V.val a)

structure Pullable (F : ∀ U, Form O q U → Form O p U) : Prop where
  down : ∀ {U V} (h : V ≤ U) (a : Form O q U), (F U a).down h = F V (a.down h)
  generates : ∀ {U} (v : Fin p → P O U), (∀ i, VectorField (v i)) → Generated (pull F (symb v))

variable {F : ∀ U, Form O q U → Form O p U}

lemma Pullable.gen (hf : Pullable F) {s : Raw O p U} (hs : Generated s) :
    Generated (pull F s) := by
  induction hs with
  | zero => exact .zero
  | gen v hv => exact hf.generates v hv
  | add _ _ a b => exact .add a b
  | scale c _ a => exact .scale c a
  | op A ha _ a => exact .op A ha a

def dual (hf : Pullable F) (U : Opens T) : S O (term C p) U →+ S O (term C q) U where
  toFun s := by
    let z : sections C p U := s
    refine (⟨pull F z.val,?_,?_⟩ : sections C q U)
    · intro V h W k a
      unfold pull
      rw [z.property.1 V h W k,hf.down]
    · intro x hx
      obtain ⟨V,h,v,g⟩ := z.property.2 x hx
      exact ⟨V,h,v,hf.gen g⟩
  map_zero' := rfl
  map_add' _ _ := rfl

lemma dualLinear (hf : Pullable F) (A : P O U) (ha : DifferentialOperator A)
    (s : S O (term C p) U) :
    dual C hf U ((term C p).act A s) = (term C q).act A (dual C hf U s) := by
  apply raw_inj C
  change pull F (raw C ((term C p).act A s)) = _
  rw [raw_act C _ ha,raw_act C _ ha]
  rfl

lemma dualRestrict (hf : Pullable F) (h : V ≤ U) (s : S O (term C p) U) :
    rst O (term C q) h (dual C hf U s) = dual C hf V (rst O (term C p) h s) := rfl

lemma vanishes (s : S O (term C p) U) (a : Form O p U)
    (ha : ∀ V v, (∀ i, VectorField (v i)) → a.val V v = 0) :
    raw C s ⟨U,le_refl U⟩ a = 0 := by
  let z : sections C p U := s
  have kill {V : Opens T} (h : V ≤ U) (t : Raw O p V) (ht : Generated t) :
      t ⟨V,le_refl V⟩ (a.down h) = 0 := by
    induction ht with
    | zero => rfl
    | gen v hv => exact ha ⟨V,h⟩ v hv
    | add _ _ x y => exact (congrArg₂ (· + ·) x y).trans (zero_add _)
    | scale c _ x => exact (congrArg (c • ·) x).trans (smul_zero _)
    | op A _ _ x => exact (congrArg (A ⟨V,le_refl V⟩) x).trans (map_zero _)
  apply O.faithful
  funext x
  obtain ⟨V,h,v,g⟩ := z.property.2 x x.property
  have e : restrict O.F h (raw C s ⟨U,le_refl U⟩ a) = 0 :=
    (z.property.1 U le_rfl V h a).trans (kill h _ g)
  have r := O.natural h (raw C s ⟨U,le_refl U⟩ a) ⟨x,v⟩
  rw [e,map_zero] at r
  rw [map_zero]
  exact r.symm

lemma squareOf (hf : Pullable F) {r : ℕ} {G : ∀ U, Form O p U → Form O r U}
    (hg : Pullable G)
    (sq : ∀ V (a : Form O q V) W v, (∀ i, VectorField (v i)) →
      (G V (F V a)).val W v = 0) (s : S O (term C r) U) :
    dual C hf U (dual C hg U s) = 0 := by
  apply raw_inj C
  funext V a
  exact vanishes C (rst O (term C r) V.property s) _ (sq V.val a)
end Dual

def derivZero (U : Opens T) (a : Form O 0 U) : Form O 1 U where
  val V v := ev O (v 0) (a.val V Fin.elim0)
  res V h W k v hv := by
    unfold ev
    rw [(hv 0).1 V le_rfl W k,a.res V h W k Fin.elim0 (fun i => Fin.elim0 i)]
    rw [Subsingleton.elim (fun i : Fin 0 => cut k (Fin.elim0 i : P O V))
      (Fin.elim0 : Fin 0 → P O W)]
    rfl
  alt _ _ _ i j ne := (ne (Subsingleton.elim i j)).elim
  add V v _ i A _ := by
    have e : i = 0 := Subsingleton.elim _ _
    subst i
    simp only [Function.update_self]
    rfl
  bal V v _ i f := by
    have e : i = 0 := Subsingleton.elim _ _
    subst i
    simp only [Function.update_self,ev,Pi.mul_apply,Module.End.mul_apply,times,ri]

lemma pullZero_eq (v : Fin 1 → P O U) : pull derivZero (symb v) = post (v 0) (symb Fin.elim0) := by
  funext V a
  apply congrArg (v 0 V)
  apply congrArg (a.val ⟨V.val,le_refl V.val⟩)
  exact Subsingleton.elim _ _

lemma pullZero (C : Closed O) : Pullable (derivZero (O := O)) where
  down _ _ := rfl
  generates v hv := by
    rw [pullZero_eq]
    exact .op _ (C.field _ (hv 0)) (.gen Fin.elim0 (fun i => Fin.elim0 i))

lemma firstFormula (v : Fin 1 → P O U) (hv : ∀ i, VectorField (v i)) :
    dual C (pullZero C) U (wedge C v) = (term C 0).act (v 0) (wedge C Fin.elim0) := by
  apply raw_inj C
  change pull derivZero (raw C (wedge C v)) = _
  rw [raw_wedge C hv,raw_act C _ (C.field _ (hv 0)),raw_wedge C (fun i => Fin.elim0 i)]
  exact pullZero_eq v

lemma vfOne {A : P O U} (a : VectorField A) : ev O A (O.one U) = 0 := by
  have t := a.2 U le_rfl (O.one U) (O.one U)
  have u (f : R O U) : O.mul (O.one U) f = f := by
    apply O.faithful
    rw [O.product,O.unit,one_mul]
  have w (f : R O U) : O.mul f (O.one U) = f := by
    apply O.faithful
    rw [O.product,O.unit,mul_one]
  rw [u,w,u] at t
  exact add_left_cancel ((add_zero _).trans t).symm

lemma aug_d (s : S O (term C 1) U) : aug C U (dual C (pullZero C) U s) = 0 := by
  apply vanishes C s (derivZero U (unitForm O U))
  intro V v hv
  exact vfOne (hv 0)

open Classical

/-- A dual family on an open. A test takes a scalar multiple of a dual basis form.
The reconstruction equality only needs to be tested on vector fields. -/
structure Tests (O : Functions T) (U : Opens T) (q : ℕ) (I : Type) [Fintype I]
    (b : I → Fin q → P O U) where
  fields : ∀ i j, VectorField (b i j)
  probe : ∀ V : Set.Iic U, I → R O V.val → Form O q V.val
  down : ∀ V (h : V ≤ U) W (k : W ≤ V) i f,
    (probe ⟨V,h⟩ i f).down k = probe ⟨W,k.trans h⟩ i (restrict O.F k f)
  scalar : ∀ V i f v, (∀ j, VectorField (v j)) →
    symb v ⟨V.val,le_refl V.val⟩ (probe V i f) =
      O.mul (symb v ⟨V.val,le_refl V.val⟩ (probe V i (O.one V.val))) f
  duality : ∀ V i j f, symb (b j) V (probe V i f) = if _ : j = i then f else 0
  recover : ∀ V (a : Form O q V.val) v, (∀ j, VectorField (v j)) →
    symb v ⟨V.val,le_refl V.val⟩ a =
      ∑ i, symb v ⟨V.val,le_refl V.val⟩ (probe V i (symb (b i) V a))

namespace Tests
variable {I : Type} [Fintype I] {b : I → Fin q → P O U} (B : Tests O U q I b)

def onTest (s : Raw O q V) (h : V ≤ U) (i : I) (f : R O V) : R O V :=
  s ⟨V,le_refl V⟩ (B.probe ⟨V,h⟩ i f)

lemma test_res {s : Raw O q V} (hs : Consistent s) (h : V ≤ U) (k : W ≤ V) (i : I)
    (f : R O V) : restrict O.F k (B.onTest s h i f) =
      B.onTest (dropTo k s) (k.trans h) i (restrict O.F k f) := by
  unfold onTest
  rw [hs V le_rfl W k,B.down]
  rfl

lemma timesConst (c : ℂ) (f : R O V) :
    O.mul (c • O.one V) f = c • f := by
  apply O.faithful
  rw [O.product,map_smul,O.unit,smul_mul_assoc,one_mul,map_smul]

include C in
lemma test_generated {s : Raw O q V} (hs : Generated s) (h : V ≤ U) (i : I) :
    ∃ A : P O V, DifferentialOperator A ∧
      ∀ W (k : W ≤ V) (f : R O W), B.onTest (dropTo k s) (k.trans h) i f = A ⟨W,k⟩ f := by
  induction hs with
  | zero =>
    refine ⟨_,C.fn (0 : R O V),?_⟩
    intro W k f
    change 0 = O.mul (restrict O.F k 0) f
    apply O.faithful
    rw [map_zero,map_zero,O.product,map_zero,zero_mul]
  | gen v hv =>
    refine ⟨_,C.fn (B.onTest (symb v) h i (O.one V)),?_⟩
    intro W k f
    change B.onTest (symb (fun j => cut k (v j))) (k.trans h) i f =
      O.mul (restrict O.F k (B.onTest (symb v) h i (O.one V))) f
    rw [B.test_res (Generated.gen v hv).nat,resOne]
    exact B.scalar ⟨W,k.trans h⟩ i f _ (fun j => vfCut k (hv j))
  | add _ _ a d =>
    obtain ⟨A,ha,e⟩ := a
    obtain ⟨D,hd,l⟩ := d
    exact ⟨_,C.add _ _ ha hd,fun W k f => congrArg₂ (· + ·) (e W k f) (l W k f)⟩
  | scale c _ a =>
    obtain ⟨A,ha,e⟩ := a
    refine ⟨_,C.comp _ _ (C.fn (c • O.one V)) ha,?_⟩
    intro W k f
    simp only [Pi.mul_apply,Module.End.mul_apply,times,map_smul,resOne,timesConst]
    exact congrArg (c • ·) (e W k f)
  | op D hd _ a =>
    obtain ⟨A,ha,e⟩ := a
    exact ⟨_,C.comp _ _ hd ha,fun W k f => congrArg (D ⟨W,k⟩) (e W k f)⟩

lemma test_local (s : S O (term C q) U) (i : I) (h : V ≤ U) (x : V) :
    ∃ W : Opens T, ∃ k : W ≤ V, x.val ∈ W ∧ ∃ A : P O W, DifferentialOperator A ∧
      ∀ D (l : D ≤ W) (f : R O D),
        B.onTest (dropTo (l.trans (k.trans h)) (raw C s)) (l.trans (k.trans h)) i f =
          A ⟨D,l⟩ f := by
  have g : LocalGen (raw C s) := (show sections C q U from s).property.2
  obtain ⟨W,k,w,t⟩ := g.down C h x x.property
  exact ⟨W,k,w,B.test_generated C t (k.trans h) i⟩

def coeff (s : S O (term C q) U) (i : I) : P O U := fun V =>
  { toFun := B.onTest (dropTo V.property (raw C s)) V.property i
    map_add' := by
      intro f g
      apply O.faithful
      funext x
      obtain ⟨W,k,w,A,_,e⟩ := B.test_local C s i V.property x
      have t : Consistent (dropTo V.property (raw C s)) :=
        fun D l => (show sections C q U from s).property.1 D (l.trans V.property)
      have r (f : R O V.val) :
          O.ev V.val (B.onTest (dropTo V.property (raw C s)) V.property i f) x =
            O.ev W (A ⟨W,le_refl W⟩ (restrict O.F k f)) ⟨x,w⟩ := by
        exact (O.natural k _ ⟨x,w⟩).symm.trans (congrArg (fun z => O.ev W z ⟨x,w⟩)
          ((B.test_res t V.property k i f).trans (e W le_rfl _)))
      rw [map_add,Pi.add_apply,r,r,r,map_add,map_add,map_add,Pi.add_apply]
    map_smul' := by
      intro c f
      apply O.faithful
      funext x
      obtain ⟨W,k,w,A,_,e⟩ := B.test_local C s i V.property x
      have t : Consistent (dropTo V.property (raw C s)) :=
        fun D l => (show sections C q U from s).property.1 D (l.trans V.property)
      have r (f : R O V.val) :
          O.ev V.val (B.onTest (dropTo V.property (raw C s)) V.property i f) x =
            O.ev W (A ⟨W,le_refl W⟩ (restrict O.F k f)) ⟨x,w⟩ := by
        exact (O.natural k _ ⟨x,w⟩).symm.trans (congrArg (fun z => O.ev W z ⟨x,w⟩)
          ((B.test_res t V.property k i f).trans (e W le_rfl _)))
      simp only [RingHom.id_apply,map_smul,Pi.smul_apply,r] }


lemma coeff_valid (s : S O (term C q) U) (i : I) : DifferentialOperator (B.coeff C s i) := by
  constructor
  · intro V h W k f
    exact B.test_res (s := dropTo h (raw C s))
      (fun D l => (show sections C q U from s).property.1 D (l.trans h)) h k i f
  · intro x hx
    obtain ⟨V,h,v,A,ha,e⟩ := B.test_local C s i (le_refl U) ⟨x,hx⟩
    have t : cut h (B.coeff C s i) = A := by
      funext W
      exact LinearMap.ext (e W.val W.property)
    obtain ⟨W,k,w,m,l⟩ := ha.2 x v
    exact ⟨W,k.trans h,w,m,by rw [← t] at l; exact l⟩

lemma recoverGen {s : Raw O q V} (hs : Generated s) (h : V ≤ U) (a : Form O q V) :
    s ⟨V,le_refl V⟩ a =
      ∑ i, B.onTest s h i (symb (b i) ⟨V,h⟩ a) := by
  induction hs with
  | zero => simp [onTest]
  | gen v hv => exact B.recover ⟨V,h⟩ a v hv
  | add _ _ x y =>
    simp only [onTest,Pi.add_apply,Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) x y
  | scale c _ x =>
    simp only [onTest,Pi.smul_apply,← Finset.smul_sum]
    exact congrArg (c • ·) x
  | op A _ _ x =>
    simp only [onTest,post,← map_sum]
    exact congrArg (A ⟨V,le_refl V⟩) x

def sample (V : Set.Iic U) (a : Form O q V.val) : S O (term C q) U →+ R O V.val where
  toFun s := raw C s V a
  map_zero' := rfl
  map_add' _ _ := rfl

include B
lemma sample_act (V : Set.Iic U) (a : Form O q V.val) (A : P O U)
    (ha : DifferentialOperator A) (i : I) :
    sample C V a ((term C q).act A (wedge C (b i))) = A V (symb (b i) V a) := by
  change raw C _ V a = _
  rw [raw_act C A ha,raw_wedge C (B.fields i)]
  rfl

lemma spanning (s : S O (term C q) U) :
    s = ∑ i, (term C q).act (B.coeff C s i) (wedge C (b i)) := by
  let t := ∑ i, (term C q).act (B.coeff C s i) (wedge C (b i))
  have e (V : Set.Iic U) (a : Form O q V.val) (hs : Generated (dropTo V.property (raw C s))) :
      raw C s V a = raw C t V a := by
    change _ = sample C V a (∑ i, _)
    rw [map_sum]
    refine (B.recoverGen hs V.property a).trans (Finset.sum_congr rfl ?_)
    intro i _
    exact (B.sample_act C V a _ (B.coeff_valid C s i) i).symm
  apply raw_inj C
  funext V a
  apply O.faithful
  funext x
  have g : LocalGen (raw C s) := (show sections C q U from s).property.2
  obtain ⟨W,k,w,l⟩ := g.down C V.property x x.property
  have r (z : S O (term C q) U) :
      O.ev V.val (raw C z V a) x =
      O.ev W (raw C z ⟨W,k.trans V.property⟩ (a.down k)) ⟨x,w⟩ :=
    (O.natural k _ ⟨x,w⟩).symm.trans (congrArg (fun u => O.ev W u ⟨x,w⟩)
      ((show sections C q U from z).property.1 _ V.property _ k a))
  exact (r s).trans ((congrArg (fun u => O.ev W u ⟨x,w⟩)
    (e ⟨W,k.trans V.property⟩ (a.down k) l)).trans (r t).symm)

lemma basis (s : S O (term C q) U) : ∃! c : I → P O U,
    (∀ i, DifferentialOperator (c i)) ∧ s = ∑ i, (term C q).act (c i) (wedge C (b i)) := by
  refine ⟨B.coeff C s,⟨B.coeff_valid C s,B.spanning C s⟩,?_⟩
  rintro c ⟨hc,e⟩
  funext i V
  apply LinearMap.ext
  intro f
  change c i V f = sample C V (B.probe V i f) s
  rw [e,map_sum]
  rw [Finset.sum_eq_single i]
  · rw [B.sample_act C _ _ _ (hc i),B.duality]; simp
  · intro j _ ne
    rw [B.sample_act C _ _ _ (hc j),B.duality]; simp [ne]
  · simp

end Tests


def functionForm (f : R O U) : Form O 0 U where
  val V _ := restrict O.F V.property f
  res _ _ _ _ _ _ := rr _ _ _
  alt _ _ _ i := Fin.elim0 i
  add _ _ _ i := Fin.elim0 i
  bal _ _ _ i := Fin.elim0 i

def zeroTests (I : Type) [Fintype I] [Unique I] (b : I → Fin 0 → P O U) :
    Tests O U 0 I b where
  fields _ j := Fin.elim0 j
  probe _ _ := functionForm
  down V h W k i f := by
    unfold Form.down functionForm
    congr 1
    funext D a
    exact (rr k D.property f).symm
  scalar V i f v hv := by
    simp only [symb,functionForm,ri]
    apply O.faithful
    rw [O.product,O.unit,one_mul]
  duality V i j f := by
    simp [symb,functionForm,ri,Subsingleton.elim j i]
  recover V a v hv := by
    rw [Fintype.sum_unique]
    simp only [symb,functionForm,ri]
    exact congrArg (a.val ⟨V.val,le_refl V.val⟩) (Subsingleton.elim _ _)

lemma basisZero {n : ℕ} (b : Fin n → P O U) (s : S O (term C 0) U) :
    ∃! c : (Fin 0 ↪o Fin n) → P O U,
      (∀ i, DifferentialOperator (c i)) ∧
      s = ∑ i, (term C 0).act (c i) (wedge C (fun j => b (i j))) := by
  let : Unique (Fin 0 ↪o Fin n) :=
    { default := OrderEmbedding.ofStrictMono Fin.elim0 (fun {i} => Fin.elim0 i)
      uniq := fun _ => by ext i; exact Fin.elim0 i }
  exact (zeroTests (Fin 0 ↪o Fin n) (fun i j => b (i j))).basis C s


lemma vfBracket {A B : P O U} (a : VectorField A) (b : VectorField B) :
    VectorField (A * B - B * A) := by
  constructor
  · intro V h W k f
    simp only [Pi.sub_apply,Pi.mul_apply,LinearMap.sub_apply,Module.End.mul_apply,map_sub,
      a.1 V h W k,b.1 V h W k]
  · intro V h f g
    simp only [Pi.sub_apply,Pi.mul_apply,LinearMap.sub_apply,Module.End.mul_apply,
      b.2 V h,a.2 V h,map_add,map_sub]
    apply O.faithful
    simp only [map_add,map_sub,O.product,sub_mul]
    abel

def rhs (v : Fin (q+1) → P O U) : S O (term C q) U :=
  (∑ i, (-1 : ℤ)^i.val • (term C q).act (v i) (wedge C (v ∘ i.succAbove))) +
    brackets O (term C) (wedge C) v

lemma pairFields (v : Fin (q+2) → P O U) (hv : ∀ i, VectorField (v i))
    (i : Fin (q+2)) (j : Fin (q+1)) :
    ∀ l, VectorField (Fin.cons (α := fun _ => P O U) (v i * v (i.succAbove j) - v (i.succAbove j) * v i)
      (v ∘ i.succAbove ∘ j.succAbove) l) := by
  intro l
  cases l using Fin.cases with
  | zero => rw [Fin.cons_zero]; exact vfBracket (hv i) (hv _)
  | succ l => rw [Fin.cons_succ]; exact hv _

lemma cutCons (h : V ≤ U) (A : P O U) (v : Fin q → P O U) :
    (fun i => cut h (Fin.cons (α := fun _ => P O U) A v i)) = Fin.cons (cut h A) (fun i => cut h (v i)) := by
  funext i
  cases i using Fin.cases <;> simp

lemma rhsNatural (h : V ≤ U) (v : Fin (q+1) → P O U) (hv : ∀ i, VectorField (v i)) :
    rst O (term C q) h (rhs C v) = rhs C (fun i => cut h (v i)) := by
  unfold rhs rst
  rw [map_add,map_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul,(term C q).localAction h _ (C.field _ (hv i))]
    congr 2
    exact natural C h _ (fun j => hv (i.succAbove j))
  · cases q with
    | zero => exact map_zero _
    | succ q =>
      rw [brackets,brackets,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      split
      · rw [map_zsmul]
        have e := natural C h _ (pairFields v hv i j)
        rw [cutCons] at e
        exact congrArg ((-1 : ℤ)^(i.val + (i.succAbove j).val) • ·) e
      · exact map_zero _

def finitePart (q : ℕ) (U : Opens T) : Submodule ℂ (S O (term C q) U) where
  carrier := {s | Generated (raw C s)}
  zero_mem' := .zero
  add_mem' := fun a b => .add a b
  smul_mem' := fun c _ a => .scale c a

lemma finiteWedge {v : Fin q → P O U} (hv : ∀ i, VectorField (v i)) :
    wedge C v ∈ finitePart C q U := by
  change Generated (raw C (wedge C v))
  rw [raw_wedge C hv]
  exact .gen v hv

lemma rhsFinite (v : Fin (q+1) → P O U) (hv : ∀ i, VectorField (v i)) :
    Generated (raw C (rhs C v)) := by
  change rhs C v ∈ finitePart C q U
  apply Submodule.add_mem
  · apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_of_tower_mem
    change Generated (raw C ((term C q).act (v i) (wedge C (v ∘ i.succAbove))))
    rw [raw_act C _ (C.field _ (hv i))]
    exact .op _ (C.field _ (hv i)) (finiteWedge C (fun j => hv (i.succAbove j)))
  · cases q with
    | zero => exact Submodule.zero_mem _
    | succ q =>
      rw [brackets]
      apply Submodule.sum_mem
      intro i _
      apply Submodule.sum_mem
      intro j _
      split
      · apply Submodule.smul_of_tower_mem
        exact finiteWedge C (pairFields v hv i j)
      · exact Submodule.zero_mem _


/-- The relations needed to extend the explicit right hand side from tuples. -/
structure Tensorial : Prop where
  alt : ∀ {U q} (v : Fin (q+1) → P O U), (∀ i, VectorField (v i)) →
    ∀ i j, i ≠ j → v i = v j → rhs C v = 0
  add : ∀ {U q} (v : Fin (q+1) → P O U), (∀ i, VectorField (v i)) →
    ∀ i A, VectorField A → rhs C (Function.update v i (v i + A)) =
      rhs C v + rhs C (Function.update v i A)
  bal : ∀ {U q} (v : Fin (q+1) → P O U), (∀ i, VectorField (v i)) →
    ∀ i f, rhs C (Function.update v i (times O f * v i)) =
      (term C q).act (times O f) (rhs C v)

variable {C} (H : Tensorial C)

def exterior (H : Tensorial C) (q : ℕ) (U : Opens T) (a : Form O q U) : Form O (q+1) U where
  val V v := raw C (rhs C v) ⟨V.val,le_refl V.val⟩ (a.down V.property)
  res V h W k v hv := by
    have e := (show sections C q V from rhs C v).property.1 V le_rfl W k (a.down h)
    rw [← rhsNatural C k v hv]
    exact e
  alt V v hv i j ne e := by rw [H.alt v hv i j ne e]; rfl
  add V v hv i A ha := by rw [H.add v hv i A ha]; rfl
  bal V v hv i f := by
    rw [H.bal v hv i f,raw_act C _ (C.fn f)]
    simp only [post,times,ri]

lemma exteriorPull (q : ℕ) : Pullable (exterior H q) where
  down _ _ := rfl
  generates v hv := by
    have e : pull (exterior H q) (symb v) = raw C (rhs C v) := by
      funext V a
      simp only [pull,symb,exterior]
      rw [← rhsNatural C V.property v hv]
      rfl
    rw [e]
    exact rhsFinite C v hv

def differential (q : ℕ) (U : Opens T) := dual C (exteriorPull H q) U

lemma formula (v : Fin (q+1) → P O U) (hv : ∀ i, VectorField (v i)) :
    differential H q U (wedge C v) = rhs C v := by
  apply raw_inj C
  change pull (exterior H q) (raw C (wedge C v)) = _
  rw [raw_wedge C hv]
  funext V a
  simp only [pull,symb,exterior]
  rw [← rhsNatural C V.property v hv]
  rfl

lemma rhsZero (v : Fin 1 → P O U) :
    rhs C v = (term C 0).act (v 0) (wedge C Fin.elim0) := by
  unfold rhs
  rw [brackets,Fin.sum_univ_one,add_zero,Fin.val_zero,pow_zero,one_smul,
    Subsingleton.elim (v ∘ (0 : Fin 1).succAbove) (Fin.elim0 : Fin 0 → P O U)]

lemma augBoundary (s : S O (term C 1) U) : aug C U (differential H 0 U s) = 0 := by
  apply vanishes C s (exterior H 0 U (unitForm O U))
  intro V v hv
  simp only [exterior,rhsZero]
  exact (evaluate C _ (C.field _ (hv 0))).trans (vfOne (hv 0))

def HasTests (O : Functions T) (n : ℕ) : Prop :=
  ∀ {U : Opens T} (b : Fin n → P O U), Frame O b → ∀ q,
    Nonempty (Tests O U q (Fin q ↪o Fin n) (fun i j => b (i j)))

lemma frameDown {n : ℕ} {b : Fin n → P O U} (hb : Frame O b) (h : V ≤ U) :
    Frame O (fun i => cut h (b i)) :=
  ⟨fun i => vfCut h (hb.1 i),fun i j => congrArg (cut h) (hb.2.1 i j).eq,
    fun W k => hb.2.2 W (k.trans h)⟩

def Squares (H : Tensorial C) : Prop :=
  ∀ q U (s : S O (term C (q+2)) U), differential H q U (differential H (q+1) U s) = 0

lemma assembleTerms
    (build : ∀ {T : TopCat.{0}} (O : Functions T) (n : ℕ) (C : Closed O), Covered O n →
      HasTests O n ∧ ∃ H : Tensorial C, Squares H) : Statement := by
  intro T O n C cov
  obtain ⟨tests,H,sq⟩ := build O n C cov
  refine ⟨term C,wedge C,differential H,aug C,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,onto C,sq,?_,?_⟩
  · intro U V h q v hv; exact natural C h v hv
  · exact fun v hv => alternating C v hv
  · exact fun v hv => additive C v hv
  · exact fun v hv => balanced C v hv
  · exact fun v hv => formula H v hv
  · exact fun q U A ha s => dualLinear C (exteriorPull H q) A ha s
  · exact fun q U V h s => dualRestrict C (exteriorPull H q) h s
  · exact fun U A ha => evaluate C A ha
  · exact fun U A ha s => augLinear C A ha s
  · exact fun U V h s => augRestrict C h s
  · exact fun U s => augBoundary H s
  · intro U b hb V h q s
    exact (tests _ (frameDown hb h) q).some.basis C s


lemma pairCancel {M : Type} [AddCommGroup M] (f : Fin (q+2) → Fin (q+1) → M)
    (hf : ∀ i j, f (i.succAbove j) (j.predAbove i) = f i j) :
    ∑ i, (-1 : ℤ)^i.val • (∑ j, (-1 : ℤ)^j.val • f i j) = 0 := by
  simp only [Finset.smul_sum,smul_smul,← pow_add]
  rw [← Fintype.sum_prod_type']
  apply Finset.sum_involution (fun p _ => (p.1.succAbove p.2,p.2.predAbove p.1))
  · rintro ⟨i,j⟩ _
    dsimp only
    rw [hf]
    rcases j.castSucc.lt_or_ge i with h|h
    · rw [Fin.succAbove_of_castSucc_lt _ _ h,Fin.predAbove_of_castSucc_lt _ _ h]
      have e : i.val + j.val = j.castSucc.val + (i.pred (by intro a; subst i; simp at h)).val + 1 := by
        simp only [Fin.val_pred,Fin.val_castSucc]; omega
      rw [e,pow_succ,mul_neg_one,neg_smul,neg_add_cancel]
    · rw [Fin.succAbove_of_le_castSucc _ _ h,Fin.predAbove_of_le_castSucc _ _ h]
      have e : j.succ.val + (i.castPred (by intro a; subst i; simp at h)).val = i.val + j.val + 1 := by
        simp only [Fin.coe_castPred,Fin.val_succ]; omega
      rw [e,pow_succ,mul_neg_one,neg_smul,add_neg_cancel]
  · exact fun p _ _ e => Fin.succAbove_ne _ _ (congrArg Prod.fst e)
  · rintro ⟨i,j⟩ _
    exact Prod.ext (Fin.succAbove_succAbove_predAbove i j)
      (Fin.predAbove_predAbove_succAbove i j)
  · simp

lemma wedgeZero {v : Fin q → P O U} (hv : ∀ i, VectorField (v i)) (i : Fin q) (e : v i = 0) :
    wedge C v = 0 := by
  have t := balanced C v hv i 0
  rw [e,mul_zero,← e,Function.update_eq_self,(term C q).functions,map_zero] at t
  exact t

lemma bracketComm (v : Fin (q+1) → P O U) (hv : ∀ i, VectorField (v i))
    (hc : ∀ i j, Commute (v i) (v j)) : brackets O (term C) (wedge C) v = 0 := by
  cases q with
  | zero => rfl
  | succ q =>
    rw [brackets]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    split
    · rw [wedgeZero (pairFields v hv i j) 0 (by rw [Fin.cons_zero,(hc i _).eq,sub_self]),
        smul_zero]
    · rfl

lemma commFormula (v : Fin (q+1) → P O U) (hv : ∀ i, VectorField (v i))
    (hc : ∀ i j, Commute (v i) (v j)) :
    differential H q U (wedge C v) =
      ∑ i, (-1 : ℤ)^i.val • (term C q).act (v i) (wedge C (v ∘ i.succAbove)) := by
  rw [formula H v hv,rhs,bracketComm v hv hc,add_zero]

lemma diffAct (A : P O U) (ha : DifferentialOperator A) (s : S O (term C (q+1)) U) :
    differential H q U ((term C (q+1)).act A s) =
      (term C q).act A (differential H q U s) :=
  dualLinear C (exteriorPull H q) A ha s

lemma commSquare (v : Fin (q+2) → P O U) (hv : ∀ i, VectorField (v i))
    (hc : ∀ i j, Commute (v i) (v j)) :
    differential H q U (differential H (q+1) U (wedge C v)) = 0 := by
  rw [commFormula H v hv hc,map_sum]
  let f := fun (i : Fin (q+2)) (j : Fin (q+1)) =>
    (term C q).act (v i * v (i.succAbove j)) (wedge C ((v ∘ i.succAbove) ∘ j.succAbove))
  refine Eq.trans ?_ (pairCancel f ?_)
  · apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul,diffAct H _ (C.field _ (hv i)),
      commFormula H (v ∘ i.succAbove) (fun j => hv (i.succAbove j))
        (fun j k => hc (i.succAbove j) (i.succAbove k)),map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    unfold f
    rw [map_zsmul,(term C q).comp _ _ (C.field _ (hv i)) (C.field _ (hv _))]
    rfl
  · intro i j
    unfold f
    rw [Fin.succAbove_succAbove_predAbove,(hc _ i).eq]
    congr 2
    funext k
    simp only [Function.comp_apply,Fin.succAbove_succAbove_succAbove_predAbove]


lemma squares {n : ℕ} (cov : Covered O n) (tests : HasTests O n) : Squares H := by
  intro q U s
  choose D hx b hb using cov
  have hcov : U ≤ ⨆ x, U ⊓ D x := by
    intro x h
    exact Opens.mem_iSup.mpr ⟨x,h,hx x⟩
  apply (term C q).F.eq_of_locally_eq' (fun x => U ⊓ D x) U
    (fun _ => homOfLE inf_le_left) hcov
  intro x
  let V := U ⊓ D x
  have k : V ≤ U := inf_le_left
  have l : V ≤ D x := inf_le_right
  let v := fun i => cut l (b x i)
  have hv : Frame O v := frameDown (hb x) l
  change differential H q V (differential H (q+1) V (rst O (term C (q+2)) k s)) = 0
  obtain ⟨c,⟨hc,e⟩,_⟩ := (tests v hv (q+2)).some.basis C (rst O (term C (q+2)) k s)
  rw [e,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [diffAct H _ (hc i),diffAct H _ (hc i),commSquare H (fun j => v (i j))
    (fun j => hv.1 _) (fun j m => hv.2.1 _ _),map_zero]


namespace Coordinates
variable (O) (U)
def ring : Subring (U → ℂ) where
  carrier := Set.range (O.ev U)
  zero_mem' := ⟨0,map_zero _⟩
  one_mem' := ⟨_,O.unit U⟩
  add_mem' := by rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩; exact ⟨_,map_add _ f g⟩
  mul_mem' := by rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩; exact ⟨_,O.product f g⟩
  neg_mem' := by rintro _ ⟨f,rfl⟩; exact ⟨_,map_neg _ f⟩

def enc : R O U ≃+ ring O U :=
  AddEquiv.ofBijective (⟨⟨fun f => ⟨_,f,rfl⟩,Subtype.ext (map_zero _)⟩,
    fun f g => Subtype.ext (map_add _ f g)⟩ : R O U →+ ring O U)
    ⟨fun _ _ e => O.faithful U (congrArg Subtype.val e),
      fun x => by obtain ⟨f,hf⟩ := x.property; exact ⟨f,Subtype.ext hf⟩⟩

variable {O U}
lemma enc_one : enc O U (O.one U) = 1 := Subtype.ext (O.unit _)
lemma enc_mul (f g : R O U) : enc O U (O.mul f g) = enc O U f * enc O U g :=
  Subtype.ext (O.product _ _)

def res (h : V ≤ U) : ring O U →+* ring O V where
  toFun x := enc O V (restrict O.F h ((enc O U).symm x))
  map_zero' := by simp
  map_one' := by
    rw [← enc_one,(enc O U).symm_apply_apply,resOne,enc_one]
  map_add' := by intros; simp
  map_mul' x y := by
    obtain ⟨f,rfl⟩ := (enc O U).surjective x
    obtain ⟨g,rfl⟩ := (enc O U).surjective y
    rw [← enc_mul]
    simp only [AddEquiv.symm_apply_apply,resmul]
    rw [enc_mul]

lemma res_enc (h : V ≤ U) (f : R O U) :
    res h (enc O U f) = enc O V (restrict O.F h f) := by simp [res]

def mulOp (f : ring O U) : P O U := times O ((enc O U).symm f)

lemma mulOp_one : mulOp (O := O) (U := U) 1 = 1 := by
  unfold mulOp
  rw [← enc_one,AddEquiv.symm_apply_apply]
  funext V
  apply LinearMap.ext
  intro f
  apply O.faithful
  change O.ev V.val (O.mul (restrict O.F V.property (O.one U)) f) = O.ev V.val f
  rw [resOne,O.product,O.unit,one_mul]

lemma mulOp_add (f g : ring O U) : mulOp (f+g) = mulOp f + mulOp g := by
  funext V
  apply LinearMap.ext
  intro t
  apply O.faithful
  simp only [mulOp,times,map_add,Pi.add_apply,LinearMap.add_apply,O.product,add_mul]

lemma mulOp_mul (f g : ring O U) : mulOp (f*g) = mulOp f * mulOp g := by
  obtain ⟨x,rfl⟩ := (enc O U).surjective f
  obtain ⟨y,rfl⟩ := (enc O U).surjective g
  rw [← enc_mul]
  funext V
  apply LinearMap.ext
  intro t
  apply O.faithful
  simp only [mulOp,times,AddEquiv.symm_apply_apply,resmul,Pi.mul_apply,Module.End.mul_apply,
    O.product,mul_assoc]

lemma mulOp_zero : mulOp (O := O) (U := U) 0 = 0 := by
  have t := mulOp_add (O := O) (U := U) 0 0
  rw [zero_add] at t
  exact add_left_cancel (t.symm.trans (add_zero _).symm)

variable {n : ℕ} (b : Fin n → P O U)
def lin (x : Fin n → ring O U) := ∑ i, mulOp (x i) * b i

lemma lin_add (x y : Fin n → ring O U) : lin b (x+y) = lin b x + lin b y := by
  simp only [lin,Pi.add_apply,mulOp_add,add_mul,Finset.sum_add_distrib]

lemma lin_smul (c : ring O U) (x : Fin n → ring O U) :
    lin b (c • x) = mulOp c * lin b x := by
  simp only [lin,Pi.smul_apply,smul_eq_mul,mulOp_mul,mul_assoc,Finset.mul_sum]

lemma lin_basis (i : Fin n) : lin b (Pi.basisFun (ring O U) (Fin n) i) = b i := by
  unfold lin
  rw [Finset.sum_eq_single i]
  · simp [Pi.basisFun_apply,mulOp_one]
  · intro j _ e
    simp [Pi.basisFun_apply,e,mulOp_zero]
  · simp

lemma vfLin (hb : Frame O b) (x : Fin n → ring O U) : VectorField (lin b x) := by
  unfold lin
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    constructor
    · intro D h E k f; exact map_zero _
    intro D h f g
    change 0 = O.mul 0 g + O.mul f 0
    rw [map_zero,add_zero]
    apply O.faithful
    rw [map_zero,O.product,map_zero,zero_mul]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact vfAdd (vfMul _ (hb.1 i)) ih

lemma lin_cut (h : V ≤ U) (x : Fin n → ring O U) :
    cut h (lin b x) = lin (fun i => cut h (b i)) (fun i => res h (x i)) := by
  funext W
  simp only [cut,lin,Finset.sum_apply,Pi.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mulOp,times,res,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,
    AddEquiv.symm_apply_apply,rr]


variable {b}
lemma lin_iff (hb : Frame O b) (A : P O U) (ha : VectorField A) :
    ∃! x, lin b x = A := by
  obtain ⟨f,hf,hu⟩ := hb.2.2 U le_rfl A ha
  refine ⟨fun i => enc O U (f i),?_,?_⟩
  · simp only [lin,mulOp,AddEquiv.symm_apply_apply]; exact hf.symm
  · intro y hy
    have t := hu (fun i => (enc O U).symm (y i)) hy.symm
    rw [← t]
    simp

def coord (hb : Frame O b) (A : P O U) : Fin n → ring O U :=
  if ha : VectorField A then (lin_iff hb A ha).exists.choose else 0

lemma lin_coord (hb : Frame O b) {A : P O U} (a : VectorField A) : lin b (coord hb A) = A := by
  rw [coord,dite_eq_left a]
  exact (lin_iff hb A a).exists.choose_spec

lemma coord_lin (hb : Frame O b) (x : Fin n → ring O U) : coord hb (lin b x) = x :=
  (lin_iff hb _ (vfLin b hb x)).unique (lin_coord hb (vfLin b hb x)) rfl

lemma coord_add (hb : Frame O b) {A B : P O U} (a : VectorField A) (d : VectorField B) :
    coord hb (A+B) = coord hb A + coord hb B := by
  conv => lhs; rw [← lin_coord hb a,← lin_coord hb d,← lin_add,coord_lin]

lemma coord_scale (hb : Frame O b) {A : P O U} (a : VectorField A) (f : R O U) :
    coord hb (times O f * A) = enc O U f • coord hb A := by
  conv => rhs; rw [← coord_lin hb (enc O U f • coord hb A),lin_smul,lin_coord hb a,
    mulOp,AddEquiv.symm_apply_apply]

lemma coord_cut (hb : Frame O b) {A : P O U} (a : VectorField A) (h : V ≤ U) :
    coord (frameDown hb h) (cut h A) = fun i => res h (coord hb A i) := by
  conv => lhs; rw [← lin_coord hb a,lin_cut,coord_lin]

open exteriorPower Set.powersetCard
abbrev Idx (n q : ℕ) := Fin q ↪o Fin n

section Minor
variable {K : Type} [CommRing K]
def minor (i : Idx n q) : (Fin n → K) [⋀^Fin q]→ₗ[K] K :=
  (ιMultiDual K q (Pi.basisFun K (Fin n)) (ofFinEmbEquiv i)).compAlternatingMap (ιMulti K q)

lemma minor_det (i : Idx n q) (x : Fin q → Fin n → K) :
    minor i x = (Matrix.of fun j k => x j (i k)).det := by
  simp [minor,ιMultiDual_apply_ιMulti]

lemma minor_basis (i j : Idx n q) :
    minor i (fun k => Pi.basisFun K (Fin n) (j k)) = if j = i then (1 : K) else 0 := by
  have e : ιMulti K q (fun k => Pi.basisFun K (Fin n) (j k)) =
      ιMulti_family K q (Pi.basisFun K (Fin n)) (ofFinEmbEquiv j) := by
    simp [ιMulti_family,Function.comp_def]
  unfold minor
  rw [LinearMap.compAlternatingMap_apply,e]
  split
  · subst j; exact ιMultiDual_apply_diag _ _ _ _
  · rename_i ne
    exact ιMultiDual_apply_nondiag _ _ _ _ _ (fun eq => ne (ofFinEmbEquiv.injective eq.symm))

lemma reconstruct (a : (Fin n → K) [⋀^Fin q]→ₗ[K] K) (x : Fin q → Fin n → K) :
    a x = ∑ i : Idx n q, minor i x * a (fun j => Pi.basisFun K (Fin n) (i j)) := by
  let e := Pi.basisFun K (Fin n)
  let L := alternatingMapLinearEquiv a
  have h := congrArg L ((e.exteriorPower q).sum_repr (ιMulti K q x))
  rw [map_sum] at h
  refine (alternatingMapLinearEquiv_apply_ιMulti a x).symm.trans (h.symm.trans ?_)
  refine Fintype.sum_equiv ofFinEmbEquiv.symm _ _ ?_
  intro i
  rw [map_smul,smul_eq_mul,basis_repr_apply,basis_apply]
  simp [L,e,minor,ιMulti_family,Function.comp_def]
end Minor


lemma update_map {X Y : Type} (f : X → Y) (v : Fin q → X) (i : Fin q) (x : X) :
    (fun j => f (Function.update v i x j)) = Function.update (fun j => f (v j)) i (f x) := by
  funext j
  by_cases h : j = i <;> simp [h]

def asAlt (hb : Frame O b) (a : Form O q U) :
    (Fin n → ring O U) [⋀^Fin q]→ₗ[ring O U] ring O U where
  toFun v := enc O U (a.val ⟨U,le_refl U⟩ (fun j => lin b (v j)))
  map_update_add' v i x y := by
    rename_i d
    have hd : d = instDecidableEqFin q := Subsingleton.elim _ _
    subst d
    simp only [update_map,lin_add]
    have t := a.add ⟨U,le_refl U⟩ _ (vfUpdate (fun j => vfLin b hb (v j)) i (vfLin b hb x))
      i _ (vfLin b hb y)
    rw [Function.update_self,Function.update_idem,Function.update_idem] at t
    rw [t,map_add]
  map_update_smul' v i c x := by
    rename_i d
    have hd : d = instDecidableEqFin q := Subsingleton.elim _ _
    subst d
    simp only [update_map,lin_smul]
    have t := a.bal ⟨U,le_refl U⟩ _ (vfUpdate (fun j => vfLin b hb (v j)) i (vfLin b hb x))
      i ((enc O U).symm c)
    rw [Function.update_self,Function.update_idem] at t
    rw [mulOp,t,enc_mul,AddEquiv.apply_symm_apply,smul_eq_mul]
  map_eq_zero_of_eq' v i j e ne := by
    rw [a.alt _ _ (fun j => vfLin b hb (v j)) i j ne (congrArg (lin b) e),map_zero]

def probeVal (hb : Frame O b) (i : Idx n q) (f : R O U) (v : Fin q → P O U) : R O U :=
  (enc O U).symm (minor i (fun j => coord hb (v j)) * enc O U f)

lemma probeRes (hb : Frame O b) (i : Idx n q) (f : R O U) (v : Fin q → P O U)
    (hv : ∀ j, VectorField (v j)) (h : V ≤ U) :
    restrict O.F h (probeVal hb i f v) =
      probeVal (frameDown hb h) i (restrict O.F h f) (fun j => cut h (v j)) := by
  apply (enc O V).injective
  rw [← res_enc]
  simp only [probeVal,AddEquiv.apply_symm_apply,map_mul,res_enc,minor_det,RingHom.map_det]
  congr 2
  ext j k
  simp [coord_cut hb (hv j)]

def probe (hb : Frame O b) (i : Idx n q) (f : R O U) : Form O q U where
  val V := probeVal (frameDown hb V.property) i (restrict O.F V.property f)
  res V h W k v hv := by
    rw [probeRes _ _ _ _ hv,rr]
  alt V v hv j k ne e := by
    unfold probeVal
    rw [AlternatingMap.map_eq_zero_of_eq (minor i) (fun l => coord (frameDown hb V.property) (v l)) (congrArg (coord (frameDown hb V.property)) e) ne,
      zero_mul,map_zero]
  add V v hv j A ha := by
    simp only [probeVal,update_map,coord_add _ (hv j) ha,AlternatingMap.map_update_add,
      Function.update_eq_self,add_mul,map_add]
  bal V v hv j g := by
    apply (enc O V.val).injective
    simp only [probeVal,update_map,coord_scale _ (hv j),AlternatingMap.map_update_smul,
      Function.update_eq_self,smul_eq_mul,AddEquiv.apply_symm_apply,enc_mul,mul_assoc]

lemma probe_down (hb : Frame O b) (i : Idx n q) (f : R O U) (h : V ≤ U) :
    (probe hb i f).down h = probe (frameDown hb h) i (restrict O.F h f) := by
  unfold Form.down probe
  congr 1
  funext D a
  rw [rr]

lemma probe_top (hb : Frame O b) (i : Idx n q) (f : R O U) (v : Fin q → P O U) :
    symb v ⟨U,le_refl U⟩ (probe hb i f) = probeVal hb i f v := by
  simp only [symb,probe,ri]
  rfl


lemma probeBasis (hb : Frame O b) (i j : Idx n q) (f : R O U) :
    probeVal hb i f (fun k => b (j k)) = if j = i then f else 0 := by
  have e (l : Fin n) : coord hb (b l) = Pi.basisFun (ring O U) (Fin n) l := by
    rw [← coord_lin hb (Pi.basisFun _ _ l),lin_basis]
  simp only [probeVal,e,minor_basis]
  split <;> simp

lemma probeRecover (hb : Frame O b) (a : Form O q U) (v : Fin q → P O U)
    (hv : ∀ j, VectorField (v j)) :
    a.val ⟨U,le_refl U⟩ v =
      ∑ i : Idx n q, probeVal hb i (a.val ⟨U,le_refl U⟩ (fun j => b (i j))) v := by
  apply (enc O U).injective
  rw [map_sum]
  simp only [probeVal,AddEquiv.apply_symm_apply]
  have e := reconstruct (asAlt hb a) (fun j => coord hb (v j))
  simpa only [asAlt,AlternatingMap.coe_mk,MultilinearMap.coe_mk,lin_coord hb (hv _),lin_basis]
    using e

def tests (hb : Frame O b) (q : ℕ) :
    Tests O U q (Idx n q) (fun i j => b (i j)) where
  fields i j := hb.1 _
  probe V := probe (frameDown hb V.property)
  down V h W k i f := probe_down (frameDown hb h) i f k
  scalar V i f v _ := by
    rw [probe_top,probe_top]
    apply (enc O V.val).injective
    simp only [probeVal,AddEquiv.apply_symm_apply,enc_mul,enc_one,mul_one]
  duality V i j f := by
    change symb (fun k => cut V.property (b (j k))) ⟨V.val,le_refl V.val⟩ _ = _
    rw [probe_top,probeBasis]
    split <;> simp_all
  recover V a v hv := by
    simp_rw [probe_top]
    exact probeRecover (frameDown hb V.property) a v hv

end Coordinates

lemma hasTests (O : Functions T) (n : ℕ) : HasTests O n := by
  intro U b hb q
  exact ⟨Coordinates.tests hb q⟩


namespace Relations
open Function
variable (C : Closed O)
lemma slotAdd {v : Fin q → P O U} (hv : ∀ i, VectorField (v i)) (i : Fin q)
    {x y : P O U} (hx : VectorField x) (hy : VectorField y) :
    wedge C (update v i (x+y)) = wedge C (update v i x) + wedge C (update v i y) := by
  have e := additive C _ (vfUpdate hv i hx) i _ hy
  rwa [update_self,update_idem,update_idem] at e

lemma slotMul {v : Fin q → P O U} (hv : ∀ i, VectorField (v i)) (i : Fin q)
    {x : P O U} (hx : VectorField x) (f : R O U) :
    wedge C (update v i (times O f * x)) = (term C q).act (times O f) (wedge C (update v i x)) := by
  have e := balanced C _ (vfUpdate hv i hx) i f
  rwa [update_self,update_idem] at e

lemma wedgeSwap {v : Fin q → P O U} (hv : ∀ i, VectorField (v i)) (i j : Fin q) (ne : i ≠ j) :
    wedge C (v ∘ Equiv.swap i j) = -wedge C v := by
  rw [Equiv.comp_swap_eq_update]
  have a := vfAdd (hv i) (hv j)
  have z := alternating C _ (vfUpdate (vfUpdate hv j a) i a) i j ne
    (by rw [update_self,update_of_ne ne.symm,update_self])
  rw [slotAdd C (vfUpdate hv j a) i (hv i) (hv j),
    update_comm ne.symm,update_comm ne.symm,
    slotAdd C (vfUpdate hv i (hv i)) j (hv i) (hv j),
    slotAdd C (vfUpdate hv i (hv j)) j (hv i) (hv j),
    update_eq_self,update_eq_self,
    alternating C _ (vfUpdate hv j (hv i)) i j ne (by rw [update_self,update_of_ne ne]),
    update_comm ne,update_comm ne,update_eq_self,
    alternating C _ (vfUpdate hv i (hv j)) i j ne (by rw [update_self,update_of_ne ne.symm]),
    zero_add,add_zero] at z
  exact eq_neg_of_add_eq_zero_right z


lemma wedgePerm {v : Fin q → P O U} (hv : ∀ i, VectorField (v i)) (σ : Equiv.Perm (Fin q)) :
    wedge C (v ∘ σ) = (Equiv.Perm.sign σ : ℤ) • wedge C v := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => simp
  | mul_swap s x y ne ih =>
    rw [show v ∘ ⇑(s * Equiv.swap x y) = (v ∘ s) ∘ Equiv.swap x y from rfl,
      wedgeSwap C (v := v ∘ s) (fun i => hv _) _ _ ne,ih]
    simp [Equiv.Perm.sign_swap ne]

def correction (x : P O U) (v : Fin q → P O U) (j : Fin q) :=
  wedge C (update v j (x * v j - v j * x))

def piece (x : P O U) (v : Fin q → P O U) :=
  (term C q).act x (wedge C v) + (term C q).act x (wedge C v) -
    ∑ j, correction C x v j

lemma piecePerm {x : P O U} (hx : VectorField x) {v : Fin q → P O U}
    (hv : ∀ i, VectorField (v i)) (σ : Equiv.Perm (Fin q)) :
    piece C x (v ∘ σ) = (Equiv.Perm.sign σ : ℤ) • piece C x v := by
  unfold piece
  rw [wedgePerm C hv,map_zsmul,smul_sub,smul_add,Finset.smul_sum]
  congr 1
  apply Fintype.sum_equiv σ
  intro i
  unfold correction
  rw [← update_comp_eq_of_injective v σ.injective i,Function.comp_apply,
    wedgePerm C (vfUpdate hv _ (vfBracket hx (hv _)))]

lemma front {v : Fin (q+1) → P O U} (hv : ∀ i, VectorField (v i)) (i : Fin (q+1)) :
    wedge C (Fin.cons (v i) (v ∘ i.succAbove)) = (-1 : ℤ)^i.val • wedge C v := by
  rw [show Fin.cons (v i) (v ∘ i.succAbove) = v ∘ i.cycleRange.symm from
    Fin.cons_removeNth_eq_comp_cycleRange_symm v i,wedgePerm C hv]
  simp [Fin.sign_cycleRange]

lemma pieceFront {x : P O U} (hx : VectorField x) {v : Fin (q+1) → P O U}
    (hv : ∀ i, VectorField (v i)) (i : Fin (q+1)) :
    piece C x (Fin.cons (v i) (v ∘ i.succAbove)) = (-1 : ℤ)^i.val • piece C x v := by
  rw [show Fin.cons (v i) (v ∘ i.succAbove) = v ∘ i.cycleRange.symm from
    Fin.cons_removeNth_eq_comp_cycleRange_symm v i,piecePerm C hx hv]
  simp [Fin.sign_cycleRange]


lemma splitSign {M : Type} [AddCommGroup M] (i : Fin (q+1)) (j : Fin q)
    (a b : M) (h : (-1 : ℤ)^j.val • a = (-1 : ℤ)^(j.predAbove i).val • b) :
    (-1 : ℤ)^i.val • a = -((-1 : ℤ)^(i.succAbove j).val • b) := by
  rcases j.castSucc.lt_or_ge i with e|e
  · rw [Fin.succAbove_of_castSucc_lt _ _ e,Fin.val_castSucc]
    rw [Fin.predAbove_of_castSucc_lt _ _ e] at h
    have r := congrArg ((-1 : ℤ)^j.val • ·) h
    simp only [smul_smul,← pow_add,← two_mul, pow_mul,neg_one_sq,one_pow,one_smul] at r
    rw [r,smul_smul,← pow_add]
    have t : i.val + (j.val + (i.pred (by intro l; subst i; simp at e)).val) =
        j.val + 1 + 2 * (i.val-1) := by simp only [Fin.val_pred]; omega
    rw [t,pow_add,pow_mul,neg_one_sq,one_pow,mul_one,pow_succ,mul_neg_one,neg_smul]
  · rw [Fin.succAbove_of_le_castSucc _ _ e,Fin.val_succ,pow_succ,mul_neg_one,neg_smul,neg_neg]
    rw [Fin.predAbove_of_le_castSucc _ _ e,Fin.coe_castPred] at h
    have r := congrArg ((-1 : ℤ)^j.val • ·) h
    simp only [smul_smul,← pow_add,← two_mul,pow_mul,neg_one_sq,one_pow,one_smul] at r
    rw [r,smul_smul,← pow_add,show i.val + (j.val + i.val) = j.val + 2*i.val by omega,
      pow_add,pow_mul,neg_one_sq,one_pow,mul_one]

lemma omitSwap (v : Fin (q+2) → P O U) (i : Fin (q+2)) (j : Fin (q+1)) :
    (v ∘ (i.succAbove j).succAbove) ∘ (j.predAbove i).succAbove =
    (v ∘ i.succAbove) ∘ j.succAbove := by
  funext k
  simp only [comp_apply,Fin.succAbove_succAbove_succAbove_predAbove]

lemma exchange {v : Fin (q+1) → P O U} (hv : ∀ i, VectorField (v i))
    (i : Fin (q+1)) (j : Fin q) :
    (-1 : ℤ)^i.val • wedge C (update (v ∘ i.succAbove) j (v i)) =
    -((-1 : ℤ)^(i.succAbove j).val • wedge C (v ∘ (i.succAbove j).succAbove)) := by
  cases q with
  | zero => exact Fin.elim0 j
  | succ q =>
    apply splitSign
    rw [← front C (vfUpdate (v := v ∘ i.succAbove) (fun k => hv _) j (hv i)) j,
        ← front C (v := v ∘ (i.succAbove j).succAbove) (fun k => hv _) (j.predAbove i),
        update_self,update_comp_eq_of_forall_ne _ _ (Fin.succAbove_ne j),omitSwap,
        Function.comp_apply,Fin.succAbove_succAbove_predAbove]

lemma pieceAddLeft {x y : P O U} (hx : VectorField x) (hy : VectorField y)
    {v : Fin q → P O U} (hv : ∀ i, VectorField (v i)) :
    piece C (x+y) v = piece C x v + piece C y v := by
  have e (j : Fin q) : correction C (x+y) v j = correction C x v j + correction C y v j := by
    unfold correction
    rw [add_mul,mul_add,add_sub_add_comm,slotAdd C hv j (vfBracket hx (hv j)) (vfBracket hy (hv j))]
  unfold piece
  simp only [(term C q).add _ _ (C.field _ hx) (C.field _ hy),LinearMap.add_apply,e,
    Finset.sum_add_distrib]
  abel

lemma pieceAddRight {x y : P O U} (hx : VectorField x) (hy : VectorField y)
    {v : Fin q → P O U} (hv : ∀ i, VectorField (v i)) (j : Fin q) :
    piece C x (update v j (v j + y)) = piece C x v + piece C x (update v j y) := by
  have e (i : Fin q) : correction C x (update v j (v j+y)) i =
      correction C x v i + correction C x (update v j y) i := by
    unfold correction
    by_cases h : i = j
    · subst i
      simp only [update_self,update_idem,mul_add,add_mul]
      rw [add_sub_add_comm,slotAdd C hv j (vfBracket hx (hv j)) (vfBracket hx hy)]
    · rw [update_of_ne h,update_of_ne h,update_comm (Ne.symm h),update_comm (Ne.symm h),
        slotAdd C (vfUpdate hv i (vfBracket hx (hv i))) j (hv j) hy]
      rw [update_comm h,update_eq_self]
  unfold piece
  simp only [additive C v hv j y hy,map_add,e,Finset.sum_add_distrib]
  abel


lemma leibniz {x : P O U} (hx : VectorField x) (f : R O U) :
    x * times O f = times O (ev O x f) + times O f * x := by
  funext V
  apply LinearMap.ext
  intro g
  change x V (O.mul (restrict O.F V.property f) g) =
    O.mul (restrict O.F V.property (ev O x f)) g + O.mul (restrict O.F V.property f) (x V g)
  unfold ev
  rw [hx.1 U le_rfl _ V.property,hx.2 V.val V.property]

lemma actLeibniz {x : P O U} (hx : VectorField x) (f : R O U) (s : S O (term C q) U) :
    (term C q).act x ((term C q).act (times O f) s) =
      (term C q).act (times O (ev O x f)) s +
      (term C q).act (times O f) ((term C q).act x s) := by
  rw [← Module.End.mul_apply,← (term C q).comp _ _ (C.field _ hx) (C.fn f),leibniz hx,
    (term C q).add _ _ (C.fn _) (C.comp _ _ (C.fn _) (C.field _ hx)),
    (term C q).comp _ _ (C.fn _) (C.field _ hx)]
  rfl

lemma pieceMulLeft {x : P O U} (hx : VectorField x)
    {v : Fin q → P O U} (hv : ∀ i, VectorField (v i)) (f : R O U) :
    piece C (times O f * x) v = (term C q).act (times O f) (piece C x v) +
      ∑ i, (term C q).act (times O (ev O (v i) f)) (wedge C (update v i x)) := by
  have e (i : Fin q) : correction C (times O f * x) v i =
      (term C q).act (times O f) (correction C x v i) -
      (term C q).act (times O (ev O (v i) f)) (wedge C (update v i x)) := by
    apply eq_sub_iff_add_eq.mpr
    unfold correction
    rw [← slotMul C hv i hx,← slotAdd C hv i (vfBracket (vfMul f hx) (hv i))
      (vfMul _ hx),← slotMul C hv i (vfBracket hx (hv i))]
    congr 2
    rw [← mul_assoc (v i),leibniz (hv i),add_mul,mul_sub,← mul_assoc,← mul_assoc]
    abel
  simp only [piece,e,Finset.sum_sub_distrib,(term C q).comp _ _ (C.fn f) (C.field _ hx),
    Module.End.mul_apply,map_sub,map_add,map_sum]
  abel

lemma pieceMulRight {x : P O U} (hx : VectorField x)
    {v : Fin q → P O U} (hv : ∀ i, VectorField (v i)) (j : Fin q) (f : R O U) :
    piece C x (update v j (times O f * v j)) =
      (term C q).act (times O f) (piece C x v) +
      (term C q).act (times O (ev O x f)) (wedge C v) := by
  have e (i : Fin q) : correction C x (update v j (times O f * v j)) i =
      (term C q).act (times O f) (correction C x v i) +
      if i = j then (term C q).act (times O (ev O x f)) (wedge C v) else 0 := by
    unfold correction
    by_cases h : i = j
    · subst i
      rw [ite_eq_left rfl,update_self,update_idem,← slotMul C hv j (vfBracket hx (hv j)),
        ← balanced C v hv j,← slotAdd C hv j (vfMul _ (vfBracket hx (hv j))) (vfMul _ (hv j))]
      congr 2
      rw [← mul_assoc x,leibniz hx,add_mul,mul_sub,← mul_assoc,← mul_assoc]
      abel
    · rw [ite_eq_right h,add_zero,update_of_ne h,update_comm (Ne.symm h),
        slotMul C (vfUpdate hv i (vfBracket hx (hv i))) j (hv j),update_comm h,update_eq_self]
  simp only [piece,e,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    balanced C v hv j,actLeibniz C hx,map_sub,map_add,map_sum]
  abel


def total (v : Fin (q+1) → P O U) : S O (term C q) U :=
  ∑ i, (-1 : ℤ)^i.val • piece C (v i) (v ∘ i.succAbove)

lemma totalUpdate (v : Fin (q+1) → P O U) (i : Fin (q+1)) (x : P O U) :
    total C (update v i x) = (-1 : ℤ)^i.val • piece C x (v ∘ i.succAbove) +
      ∑ j : Fin q, (-1 : ℤ)^(i.succAbove j).val • piece C (v (i.succAbove j))
        (update (v ∘ (i.succAbove j).succAbove) (j.predAbove i) x) := by
  unfold total
  rw [Fin.sum_univ_succAbove _ i,update_self,
    update_comp_eq_of_forall_ne _ _ (Fin.succAbove_ne i)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [update_of_ne (Fin.succAbove_ne i j),
    ← update_comp_eq_of_injective v (Fin.succAbove_right_injective (p := i.succAbove j)) (j.predAbove i),
    Fin.succAbove_succAbove_predAbove]

lemma totalAdd {v : Fin (q+1) → P O U} (hv : ∀ i, VectorField (v i))
    (i : Fin (q+1)) {x : P O U} (hx : VectorField x) :
    total C (update v i (v i + x)) = total C v + total C (update v i x) := by
  rw [totalUpdate,totalUpdate,total,Fin.sum_univ_succAbove _ i,
    pieceAddLeft C (hv i) hx (v := v ∘ i.succAbove) (fun _ => hv _),smul_add,
    add_add_add_comm _ (∑ _, _) _ (∑ _, _),← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have e := pieceAddRight C (hv (i.succAbove j)) hx
    (v := v ∘ (i.succAbove j).succAbove) (fun _ => hv _) (j.predAbove i)
  simp only [Function.comp_apply,Fin.succAbove_succAbove_predAbove] at e
  rw [e,smul_add]

lemma totalMul {v : Fin (q+1) → P O U} (hv : ∀ i, VectorField (v i))
    (i : Fin (q+1)) (f : R O U) :
    total C (update v i (times O f * v i)) = (term C q).act (times O f) (total C v) := by
  rw [totalUpdate,total,Fin.sum_univ_succAbove _ i,
    pieceMulLeft C (hv i) (v := v ∘ i.succAbove) (fun _ => hv _) f,
    smul_add,Finset.smul_sum,add_assoc,← Finset.sum_add_distrib,map_add,map_zsmul,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have e := pieceMulRight C (hv (i.succAbove j))
    (v := v ∘ (i.succAbove j).succAbove) (fun _ => hv _) (j.predAbove i) f
  simp only [Function.comp_apply,Fin.succAbove_succAbove_predAbove] at e
  rw [e,smul_add,← map_zsmul,exchange C hv i j,map_neg,map_zsmul,map_zsmul]
  simp only [Function.comp_apply]
  abel

lemma twice_inj {M : Type} [AddCommGroup M] [Module ℂ M] {x y : M}
    (e : x+x = y+y) : x = y := by
  apply smul_right_injective M (show (2 : ℂ) ≠ 0 by norm_num)
  change (2 : ℂ) • x = (2 : ℂ) • y
  simpa only [← one_add_one_eq_two,add_smul,one_smul] using e

lemma pieceAlt {x : P O U} (hx : VectorField x) {v : Fin q → P O U}
    (hv : ∀ i, VectorField (v i)) (i j : Fin q) (ne : i ≠ j) (e : v i = v j) :
    piece C x v = 0 := by
  have a := piecePerm C hx hv (Equiv.swap i j)
  have t : v ∘ Equiv.swap i j = v := by
    rw [Equiv.comp_swap_eq_update,e,update_eq_self,← e,update_eq_self]
  rw [t,Equiv.Perm.sign_swap ne] at a
  simp only [Units.val_neg,Units.val_one,neg_smul,one_smul] at a
  apply twice_inj
  exact (eq_neg_iff_add_eq_zero.mp a).trans (zero_add _).symm

lemma totalAlt {v : Fin (q+1) → P O U} (hv : ∀ i, VectorField (v i))
    (i k : Fin (q+1)) (ne : i ≠ k) (e : v i = v k) : total C v = 0 := by
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq ne.symm
  cases q with
  | zero => exact Fin.elim0 j
  | succ q =>
    unfold total
    rw [Fin.sum_univ_succAbove _ i,Fin.sum_univ_succAbove _ j]
    have zero (l : Fin q) : piece C (v (i.succAbove (j.succAbove l)))
        (v ∘ (i.succAbove (j.succAbove l)).succAbove) = 0 := by
      let m := i.succAbove (j.succAbove l)
      obtain ⟨r,hr⟩ := Fin.exists_succAbove_eq (show i ≠ m from (Fin.succAbove_ne _ _).symm)
      obtain ⟨s,hs⟩ := Fin.exists_succAbove_eq (show i.succAbove j ≠ m from
        (Fin.succAbove_right_injective (p := i)).ne (Fin.succAbove_ne _ _).symm)
      apply pieceAlt C (hv m) (v := v ∘ m.succAbove) (fun _ => hv _) r s
      · exact fun eq => ne (hr.symm.trans ((congrArg _ eq).trans hs))
      · simp only [Function.comp_apply,hr,hs,e]
    simp only [zero,smul_zero,Finset.sum_const_zero,add_zero]
    apply eq_neg_iff_add_eq_zero.mp
    apply splitSign
    rw [← pieceFront C (hv i) (v := v ∘ i.succAbove) (fun _ => hv _) j,
      ← pieceFront C (hv (i.succAbove j)) (v := v ∘ (i.succAbove j).succAbove)
        (fun _ => hv _) (j.predAbove i),omitSwap]
    simp only [Function.comp_apply,Fin.succAbove_succAbove_predAbove,e]


lemma correctionFront {x : P O U} (hx : VectorField x)
    {v : Fin (q+1) → P O U} (hv : ∀ i, VectorField (v i)) (j : Fin (q+1)) :
    (-1 : ℤ)^j.val • correction C x v j =
      wedge C (Fin.cons (x * v j - v j * x) (v ∘ j.succAbove)) := by
  unfold correction
  rw [← front C (vfUpdate hv j (vfBracket hx (hv j))) j,update_self,
    update_comp_eq_of_forall_ne _ _ (Fin.succAbove_ne j)]

def pair (v : Fin (q+2) → P O U) (i : Fin (q+2)) (j : Fin (q+1)) :=
  -((-1 : ℤ)^i.val • correction C (v i) (v ∘ i.succAbove) j)

lemma pairSymm {v : Fin (q+2) → P O U} (hv : ∀ i, VectorField (v i))
    (i : Fin (q+2)) (j : Fin (q+1)) :
    pair C v i j = pair C v (i.succAbove j) (j.predAbove i) := by
  unfold pair
  apply congrArg Neg.neg
  rw [← neg_neg ((-1 : ℤ)^(i.succAbove j).val • _),← smul_neg]
  apply splitSign
  rw [smul_neg,correctionFront C (hv i) (v := v ∘ i.succAbove) (fun _ => hv _),
    correctionFront C (hv (i.succAbove j)) (v := v ∘ (i.succAbove j).succAbove)
      (fun _ => hv _),omitSwap]
  simp only [Function.comp_apply,Fin.succAbove_succAbove_predAbove]
  let z := v i * v (i.succAbove j) - v (i.succAbove j) * v i
  let y := v (i.succAbove j) * v i - v i * v (i.succAbove j)
  let u : Fin (q+1) → P O U := Fin.cons z (v ∘ i.succAbove ∘ j.succAbove)
  have hu : ∀ l, VectorField (u l) := pairFields v hv i j
  have hy : VectorField y := vfBracket (hv _) (hv _)
  have e : update u 0 y = Fin.cons y ((v ∘ i.succAbove) ∘ j.succAbove) := by
    funext l
    cases l using Fin.cases <;> simp [u]
  have t := additive C u hu 0 y hy
  have h := wedgeZero (C := C) (vfUpdate hu 0 (vfAdd (hu 0) hy)) 0
    (by rw [update_self]; change z+y = 0; exact sub_add_sub_cancel _ _ _ |>.trans (sub_self _))
  rw [t,e] at h
  exact eq_neg_of_add_eq_zero_left h

def upper (v : Fin (q+2) → P O U) (i : Fin (q+2)) (j : Fin (q+1)) :=
  if i < i.succAbove j then pair C v i j else 0

lemma upperSum {v : Fin (q+2) → P O U} (hv : ∀ i, VectorField (v i)) :
    ∑ i, ∑ j, upper C v i j = brackets O (term C) (wedge C) v := by
  rw [brackets]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold upper
  split
  · rename_i h
    have l : i ≤ j.castSucc := by
      by_contra! t
      rw [Fin.succAbove_of_castSucc_lt _ _ t] at h
      exact (not_lt.mpr t.le) h
    have e : (i.succAbove j).val = j.val + 1 := by
      rw [Fin.succAbove_of_le_castSucc _ _ l,Fin.val_succ]
    unfold pair
    have t := correctionFront C (hv i) (v := v ∘ i.succAbove) (fun _ => hv _) j
    rw [e,pow_add,pow_succ,mul_neg_one,mul_neg,neg_smul,mul_smul]
    congr 2
    have r := congrArg ((-1 : ℤ)^j.val • ·) t
    rw [smul_smul,← pow_add,← two_mul,pow_mul,neg_one_sq,one_pow,one_smul] at r
    exact r
  · rfl

lemma doubleBrackets {v : Fin (q+1) → P O U} (hv : ∀ i, VectorField (v i)) :
    (∑ i, ∑ j, -((-1 : ℤ)^i.val • correction C (v i) (v ∘ i.succAbove) j)) =
      brackets O (term C) (wedge C) v + brackets O (term C) (wedge C) v := by
  cases q with
  | zero => simp [brackets]
  | succ q =>
    let M := Fin (q+2) × Fin (q+1)
    let swap : M → M := fun p => (p.1.succAbove p.2,p.2.predAbove p.1)
    have inv : Involutive swap := fun p => Prod.ext
      (Fin.succAbove_succAbove_predAbove p.1 p.2) (Fin.predAbove_predAbove_succAbove p.1 p.2)
    let g : M → S O (term C (q+1)) U := fun p => upper C v p.1 p.2
    have t : (∑ p, g (swap p)) = ∑ p, g p := Equiv.sum_comp (inv.toPerm) g
    rw [← upperSum C hv,← Fintype.sum_prod_type',← Fintype.sum_prod_type']
    change _ = (∑ p, g p) + ∑ p, g p
    conv => rhs; rhs; rw [← t]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    rintro ⟨i,j⟩ _
    change pair C v i j = upper C v i j + upper C v (i.succAbove j) (j.predAbove i)
    unfold upper
    rw [Fin.succAbove_succAbove_predAbove]
    rcases lt_or_gt_of_ne (Fin.ne_succAbove i j) with a|a
    · rw [ite_eq_left a,ite_eq_right (not_lt.mpr a.le),add_zero]
    · rw [ite_eq_right (not_lt.mpr a.le),ite_eq_left a,zero_add,pairSymm C hv i j]


lemma twiceRhs {v : Fin (q+1) → P O U} (hv : ∀ i, VectorField (v i)) :
    rhs C v + rhs C v = total C v := by
  unfold rhs total piece
  rw [add_add_add_comm,← doubleBrackets C hv]
  simp only [smul_neg,smul_add,Finset.smul_sum,
    Finset.sum_add_distrib,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem tensorial : Tensorial C where
  alt v hv i j ne e := by
    apply twice_inj
    rw [twiceRhs C hv,totalAlt C hv i j ne e,zero_add]
  add v hv i x hx := by
    apply twice_inj
    rw [twiceRhs C (vfUpdate hv i (vfAdd (hv i) hx)),add_add_add_comm,
      twiceRhs C hv,twiceRhs C (vfUpdate hv i hx),totalAdd C hv i hx]
  bal v hv i f := by
    apply twice_inj
    rw [twiceRhs C (vfUpdate hv i (vfMul f (hv i))),← map_add,twiceRhs C hv,totalMul C hv]

end Relations

/-- The intrinsic analytic Spencer terms and differential, with local frame expansions. -/
theorem exists_terms : Statement := by
  apply assembleTerms
  intro T O n C cov
  exact ⟨hasTests O n,Relations.tensorial C,squares (Relations.tensorial C) cov (hasTests O n)⟩

end GeoVolumeTwo.SpencerHolTerms

