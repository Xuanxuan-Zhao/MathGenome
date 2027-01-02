import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.JamesColumnGeometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.JamesColumnExcision
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.JamesColumnNormal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.JamesColumnCochainBoundary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMRepresent
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM_StablePreadditivity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Ordinary
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.CategoryTheory.Adjunction.Additive
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Connectivity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result2_4
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesColumnCohomology
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesBonds
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Algebra.Field.ZMod

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.JamesBonds
open TriangleSpec TelescopeSpec JamesSplittingSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable [a : Preadditive CatSp] {p : ℕ} {S : Spc} {E : ℕ → Spc}
namespace Product
omit a
open Topology
variable {m n r : ℕ}

def left (x : ℝ × ℝ) := (-Real.exp x.1, x.2)
def right (x : ℝ × ℝ) := (Real.exp x.1, x.2)

def join (z : Conf m) (w : Conf n) : Conf (m+n) :=
  ⟨Fin.append (left ∘ z.val) (right ∘ w.val), Fin.append_injective_iff.mpr (by
    refine ⟨?_,?_,?_⟩
    · intro i j h
      apply z.property
      simpa [left, Prod.ext_iff] using h
    · intro i j h
      apply w.property
      simpa [right, Prod.ext_iff] using h
    · intro i j h
      have e : -Real.exp (z.val i).1 = Real.exp (w.val j).1 := congrArg Prod.fst h
      exact (ne_of_lt (lt_trans (neg_neg_of_pos (Real.exp_pos _)) (Real.exp_pos _))) e)⟩

def raw : Input m r → Input n r → Out (m+n) r
  | .inl (z,x), .inl (w,y) => project _ _ (.inl (join z w, Fin.append x y))
  | _, _ => project _ _ (.inr ())

def perm (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (m+n)) :=
  finSumFinEquiv.symm.trans ((σ.sumCongr τ).trans finSumFinEquiv)

lemma permute (z : Conf m) (w : Conf n) (x : Fin m → Spaces.sphere r)
    (y : Fin n → Spaces.sphere r) (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    raw (.inl (z,x)) (.inl (w,y)) =
    raw (.inl (⟨z.val ∘ σ,z.property.comp σ.injective⟩,x ∘ σ))
      (.inl (⟨w.val ∘ τ,w.property.comp τ.injective⟩,y ∘ τ)) := by
  refine (Quot.sound (Identify.perm (join z w) (Fin.append x y) (perm σ τ))).trans ?_
  unfold raw
  apply congrArg (project _ _)
  apply congrArg Sum.inl
  apply Prod.ext
  · apply Subtype.ext
    funext i
    cases i using Fin.addCases <;> simp [join, perm]
  · funext i
    cases i using Fin.addCases <;> simp [perm]

lemma relL {a b : Input m r} (h : Identify m (Spaces.sphere r) a b) (c : Input n r) :
    raw a c = raw b c := by
  rcases c with ⟨w,y⟩|u
  · cases h with
    | perm z x σ => exact permute z w x y σ (Equiv.refl _)
    | collapse z x i hi =>
      exact Quot.sound (Identify.collapse (join z w) (Fin.append x y) (i.castAdd n)
        (by simpa using hi))
  · cases h <;> rfl

lemma relR (a : Input m r) {b c : Input n r} (h : Identify n (Spaces.sphere r) b c) :
    raw a b = raw a c := by
  rcases a with ⟨z,x⟩|u
  · cases h with
    | perm w y τ => exact permute z w x y (Equiv.refl _) τ
    | collapse w y i hi =>
      exact Quot.sound (Identify.collapse (join z w) (Fin.append x y) (i.natAdd m)
        (by simpa using hi))
  · cases h <;> rfl

def pair : Out m r → Out n r → Out (m+n) r :=
  Quot.lift (fun a => Quot.lift (raw a) (fun _ _ => relR a)) (by
    intro a b h
    funext x
    induction x using Quot.ind with
    | _ c => exact relL h c)


lemma blockLC (m r : ℕ) : LocallyCompactSpace (Block m r) := by
  have ho : IsOpen {z : Fin m → ℝ × ℝ | Function.Injective z} := by
    have eq : {z : Fin m → ℝ × ℝ | Function.Injective z} =
        ⋂ i : Fin m, ⋂ j : Fin m, ⋂ (_ : i ≠ j), {z | z i ≠ z j} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h _ _ hij => h.ne hij, fun h i j e => by_contra fun hij => h i j hij e⟩
    rw [eq]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  let : LocallyCompactSpace (Conf m) := ho.locallyCompactSpace
  let : CompactSpace (Spaces.sphere r) :=
    inferInstanceAs (CompactSpace (P202.Cellular.Sphere (r+1)))
  let : T2Space (Spaces.sphere r) :=
    inferInstanceAs (T2Space (P202.Cellular.Sphere (r+1)))
  unfold Block
  infer_instance

lemma block_cont :
    Continuous (fun t : Block m r × Block n r => raw (.inl t.1) (.inl t.2)) := by
  apply continuous_quot_mk.comp
  apply continuous_inl.comp
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    cases i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left,Function.comp_apply,left]
      have h := (continuous_apply i).comp (continuous_subtype_val.comp
        (continuous_fst.comp (continuous_fst (X := Block m r) (Y := Block n r))))
      exact h.fst.rexp.neg.prodMk h.snd
    | right i =>
      simp only [Fin.append_right,Function.comp_apply,right]
      have h := (continuous_apply i).comp (continuous_subtype_val.comp
        (continuous_fst.comp (continuous_snd (X := Block m r) (Y := Block n r))))
      exact h.fst.rexp.prodMk h.snd
  · apply continuous_pi
    intro i
    cases i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      exact (continuous_apply i).comp (continuous_snd.comp continuous_fst)
    | right i =>
      simp only [Fin.append_right]
      exact (continuous_apply i).comp (continuous_snd.comp continuous_snd)

private lemma lc (A : Type) [TopologicalSpace A] [CompactSpace A] [T2Space A] :
    LocallyCompactSpace A := inferInstance

lemma pair_cont :
    Continuous (fun t : Spaces.product (power m r) (power n r) => pair t.1 t.2) := by
  let : LocallyCompactSpace (Block m r) := blockLC m r
  have q (k : ℕ) : IsQuotientMap (project k r) := isQuotientMap_quot_mk
  have h : Continuous (fun t : Block m r × Out n r => pair (project m r (.inl t.1)) t.2) := by
    apply (q n).continuous_lift_prod_right
    apply (Homeomorph.prodSumDistrib (X := Block m r) (Y := Block n r) (Z := Unit)).symm.isQuotientMap.continuous_iff.mpr
    apply continuous_sum_dom.mpr
    exact ⟨block_cont,continuous_const⟩
  refine @continuous_from_compactlyGenerated.{0} (Out m r × Out n r) (Out (m+n) r) instTopologicalSpaceProd _ (fun t => pair t.1 t.2) ?_
  intro K g
  let : LocallyCompactSpace K := lc K
  have h' : Continuous (fun t : Out m r × K => pair t.1 (g t.2).2) := by
    apply (q m).continuous_lift_prod_left
    apply (Homeomorph.sumProdDistrib (X := Block m r) (Y := Unit) (Z := K)).symm.isQuotientMap.continuous_iff.mpr
    apply continuous_sum_dom.mpr
    refine ⟨h.comp (continuous_fst.prodMk (g.continuous.snd.comp continuous_snd)),?_⟩
    have z (x : Out n r) : pair (project m r (.inr ())) x = project (m+n) r (.inr ()) := by
      induction x using Quot.ind with
      | _ a => cases a <;> rfl
    exact continuous_const.congr fun t => (z (g t.2).2).symm
  exact h'.comp (g.continuous.fst.prodMk continuous_id)

lemma base (t : Out m r × Out n r)
    (h : t.1 = (power m r).point ∨ t.2 = (power n r).point) :
    pair t.1 t.2 = (power (m+n) r).point := by
  rcases t with ⟨x,y⟩
  change x = _ ∨ y = _ at h
  rcases h with rfl|rfl
  · induction y using Quot.ind with
    | _ a => cases a <;> rfl
  · induction x using Quot.ind with
    | _ a => cases a <;> rfl

/-- Place the two configurations in disjoint half planes, retaining all labels. -/
def multiply (m n r : ℕ) :
    BasedMap (smash (power m r) (power n r)) (power (m+n) r) := by
  let f := fun t : Spaces.product (power m r) (power n r) => pair t.1 t.2
  have hf : ∀ a b, collapseRel (fun t : Out m r × Out n r =>
      t.1 = (power m r).point ∨ t.2 = (power n r).point) a b → f a = f b :=
    fun a b h => (base a h.1).trans (base b h.2).symm
  exact ⟨⟨Quot.lift f hf, @continuous_quot_lift (Out m r × Out n r) (Out (m+n) r) (TopologicalSpace.compactlyGenerated.{0} _) _ _ f hf pair_cont⟩, rfl⟩

end Product
/- The rank-one sign representation cancels the orientation signs on
shuffles in the Fox–Neuwirth differential (Ellenberg–Tran–Westerland,
§3.2). Each letter a below stands for the positive column size a+1. -/
namespace Columns
omit a

def merge (a b : ℕ) := a+b+1
def shuffles (a b : ℕ) := ((a+1)+(b+1)).choose (a+1)

lemma assoc (a b c : ℕ) : merge (merge a b) c = merge a (merge b c) := by
  unfold merge
  omega

lemma count (a b c : ℕ) :
    shuffles a b * shuffles (merge a b) c = shuffles b c * shuffles a (merge b c) := by
  let x := a+1
  let y := b+1
  let z := c+1
  have h := Nat.choose_mul (n := x+y+z) (k := x+y) (s := x) (by omega)
  rw [show x+y+z-x = y+z by omega,show x+y-x = y by omega, Nat.add_assoc x y z] at h
  unfold shuffles
  rw [show merge a b+1 = x+y by unfold merge x y; omega,
    show merge b c+1 = y+z by unfold merge y z; omega, Nat.add_assoc x y z]
  exact (Nat.mul_comm _ _).trans (h.trans (Nat.mul_comm _ _))

variable {G : Type*} [AddCommGroup G]

def boundary (f : List ℕ → G) : List ℕ → G
  | [] => 0
  | [_] => 0
  | a::b::l => shuffles a b • f (merge a b :: l) - boundary (fun t => f (a::t)) (b::l)

lemma bd (f : List ℕ → G) (a b : ℕ) (l : List ℕ) :
    boundary f (a::b::l) = shuffles a b • f (merge a b::l) - boundary (fun t => f (a::t)) (b::l) := rfl

lemma boundary_linearity (f g : List ℕ → G) (k : ℕ) (l : List ℕ) :
    boundary (fun t => k • f t - g t) l = k • boundary f l - boundary g l := by
  induction l generalizing f g with
  | nil => simp [boundary]
  | cons a l ih =>
    cases l with
    | nil => simp [boundary]
    | cons b l =>
      rw [bd,bd f a b l,bd g a b l,ih (fun t => f (a::t)) (fun t => g (a::t))]
      rw [smul_sub,smul_comm (shuffles a b) k,smul_sub]
      abel

lemma twice (f : List ℕ → G) (l : List ℕ) : boundary (boundary f) l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rcases l with _|⟨b,_|⟨c,l⟩⟩
    · rfl
    · simp [boundary]
    rw [bd,bd f (merge a b) c l,bd _ b c l,bd f a (merge b c) l]
    have eq : (fun t => boundary f (a::b::t)) =
        (fun t => shuffles a b • f (merge a b::t) - boundary (fun s => f (a::s)) (b::t)) :=
      funext fun t => bd f a b t
    rw [eq,boundary_linearity,smul_sub,smul_sub,← mul_smul,← mul_smul,count,assoc]
    have h := ih (fun s => f (a::s))
    rw [boundary] at h
    rw [sub_eq_zero.mp h]
    abel

/-- The normalized weight-p functional on two columns. -/
def factor (p a b : ℕ) :=
  if (a+1)+(b+1) = p then shuffles a b / p else 0

lemma factor_mul (hp : p.Prime) (a b : ℕ) :
    p * factor p a b = if (a+1)+(b+1) = p then shuffles a b else 0 := by
  unfold factor
  split
  · rename_i h
    apply Nat.mul_div_cancel'
    unfold shuffles
    rw [h]
    exact hp.dvd_choose_self (by omega) (by omega)
  · simp

lemma factor_assoc (hp : p.Prime) (a b c : ℕ) :
    shuffles a b * factor p (merge a b) c = shuffles b c * factor p a (merge b c) := by
  apply Nat.eq_of_mul_eq_mul_left hp.pos
  rw [Nat.mul_left_comm p, Nat.mul_left_comm p (shuffles b c),factor_mul hp,factor_mul hp,
    show merge a b+1+(c+1) = a+1+(merge b c+1) by unfold merge; omega]
  split
  · exact count a b c
  · simp

/-- Repeated concatenation of the two-column functional. -/
def detect (p : ℕ) (x : G) : ℕ → List ℕ → G
  | 0, [] => x
  | 0, _::_ => 0
  | _+1, [] => 0
  | _+1, [_] => 0
  | n+1, a::b::l => factor p a b • detect p x n l

lemma boundary_smul (f : List ℕ → G) (k : ℕ) (l : List ℕ) :
    boundary (fun t => k • f t) l = k • boundary f l := by
  induction l generalizing f with
  | nil => simp [boundary]
  | cons a l ih =>
    cases l with
    | nil => simp [boundary]
    | cons b l =>
      rw [bd,bd f a b l,ih (fun t => f (a::t)),smul_sub,smul_comm (shuffles a b) k]

lemma closed (hp : p.Prime) (x : G) (n : ℕ) (l : List ℕ) :
    boundary (detect p x n) l = 0 := by
  induction n generalizing l with
  | zero =>
    have z (f : List ℕ → G) (hf : ∀ a t, f (a::t) = 0) (w : List ℕ) : boundary f w = 0 := by
      induction w generalizing f with
      | nil => rfl
      | cons a w ih =>
        cases w with
        | nil => rfl
        | cons b w => rw [boundary,hf,ih (fun t => f (a::t)) (fun _ _ => hf a _),smul_zero,sub_zero]
    exact z _ (fun _ _ => rfl) l
  | succ n ih =>
    rcases l with _|⟨a,_|⟨b,_|⟨c,l⟩⟩⟩
    · rfl
    · rfl
    · simp [boundary,detect]
    rw [bd,bd _ b c l,detect,detect]
    change _ - (_ - boundary (fun t => factor p a b • detect p x n t) (c::l)) = 0
    rw [boundary_smul,ih,smul_zero,sub_zero,← mul_smul,← mul_smul,factor_assoc hp,sub_self]


def alternating (p : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => 0 :: (p-2) :: alternating p n

def weight (l : List ℕ) := (l.map Nat.succ).sum

lemma alternating_size (hp : p.Prime) (n : ℕ) :
    (alternating p n).length = 2*n ∧ weight (alternating p n) = p*n := by
  have := hp.two_le
  induction n with
  | zero => simp [alternating,weight]
  | succ n ih =>
    unfold weight at *
    simp only [alternating,List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ]
    constructor <;> omega

lemma pairing (hp : p.Prime) (n : ℕ) (x : G) :
    detect p x n (alternating p n) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have t := hp.two_le
    have h : 0+1+(p-2+1) = p := by omega
    rw [alternating,detect,ih,factor,ite_eq_left h,shuffles,h,Nat.choose_one_right,
      Nat.div_self hp.pos,one_smul]

lemma adjacent (hp : p.Prime) (n : ℕ) (f : List ℕ → ZMod p) :
    boundary f (alternating p n) = 0 := by
  have t := hp.two_le
  have h : shuffles 0 (p-2) = p := by
    rw [shuffles,show 0+1+(p-2+1) = p by omega,Nat.choose_one_right]
  have h' : shuffles (p-2) 0 = p := by
    rw [shuffles,Nat.choose_symm_add,show p-2+1+(0+1) = p by omega,Nat.choose_one_right]
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [alternating,bd,h,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    cases n with
    | zero => simp [alternating,boundary]
    | succ n =>
      rw [alternating,bd,h',nsmul_eq_mul,ZMod.natCast_self,zero_mul,
        ← alternating.eq_2 p n,ih (fun l => f (0::(p-2)::l)),sub_zero,sub_zero]

/-- No multiple of this concatenated cocycle with nonzero coefficient is a coboundary. -/
lemma nonboundary (hp : p.Prime) (n : ℕ) {x : ZMod p} (hx : x ≠ 0)
    (f : List ℕ → ZMod p) : boundary f ≠ detect p x n := by
  intro h
  exact hx ((pairing hp n x).symm.trans
    ((congrFun h (alternating p n)).symm.trans (adjacent hp n f)))


lemma support (n : ℕ) (l : List ℕ) (x : G) (h : detect p x n l ≠ 0) :
    l.length = 2*n ∧ weight l = p*n := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => simp [weight]
    | cons => exact (h rfl).elim
  | succ n ih =>
    rcases l with _|⟨a,_|⟨b,l⟩⟩
    · exact (h rfl).elim
    · exact (h rfl).elim
    rw [detect] at h
    have e : (a+1)+(b+1) = p := by
      by_contra he
      exact h (by simp [factor,he])
    obtain ⟨hl,hw⟩ := ih l (fun t => h (by rw [t,smul_zero]))
    unfold weight at *
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ]
    constructor <;> omega

/-- Prefix a single column of size p to obtain the nullhomology of p
times the detector. -/
def primitive (p : ℕ) (x : G) (n : ℕ) : List ℕ → G
  | [] => 0
  | a::l => (if a+1 = p then 1 else 0 : ℕ) • detect p x n l

lemma torsion (hp : p.Prime) (n : ℕ) (x : G) :
    boundary (primitive p x n) = p • detect p x (n+1) := by
  funext l
  rw [Pi.smul_apply]
  rcases l with _|⟨a,_|⟨b,l⟩⟩
  · simp [boundary,detect]
  · simp [boundary,detect]
  rw [bd,primitive,detect]
  have eq : (fun t => primitive p x n (a::t)) =
      (fun t => (if a+1 = p then 1 else 0 : ℕ) • detect p x n t) := rfl
  rw [eq,boundary_smul,closed hp,smul_zero,sub_zero,← mul_smul,← mul_smul,factor_mul hp,
    show merge a b + 1 = a+1+(b+1) by unfold merge; omega]
  split <;> simp

/-- Deconcatenation at the split into weights p*n and p. -/
lemma deconcat (n : ℕ) (l r : List ℕ) (hl : l.length = 2*n) :
    detect p (1 : ZMod p) (n+1) (l ++ r) =
      detect p (1 : ZMod p) n l * detect p (1 : ZMod p) 1 r := by
  induction n generalizing l with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    rw [this,List.nil_append,detect,one_mul]
  | succ n ih =>
    rcases l with _|⟨a,_|⟨b,l⟩⟩
    · simp at hl
    · simp only [List.length_cons,List.length_nil] at hl
      omega
    simp only [List.length_cons] at hl
    rw [List.cons_append,List.cons_append,detect,detect.eq_5 p (1 : ZMod p) n a b l,
      ih l (by omega),smul_mul_assoc]

/-- Match at the first block which is neither a multiple of p nor a pair
beginning in size one with total size divisible by p. -/
inductive Match (p : ℕ) : List ℕ → List ℕ → Prop
  | head (b : ℕ) (l : List ℕ) (h : ¬ p ∣ b+2) : Match p (0::b::l) ((b+1)::l)
  | single {u w} (a : ℕ) (h : p ∣ a+1) (m : Match p u w) : Match p (a::u) (a::w)
  | pair {u w} (a : ℕ) (h : p ∣ a+2) (m : Match p u w) : Match p (0::a::u) (0::a::w)

def Upper (p : ℕ) (u : List ℕ) := ∃ w, Match p u w

variable {u v w : List ℕ}

lemma Match.unique (hp : p.Prime) (m : Match p u w) (n : Match p v w) : u = v := by
  have no : ¬ p ∣ 0+1 := hp.not_dvd_one
  induction m generalizing v with
  | head b l h => cases n <;> first | rfl | contradiction
  | single a h m ih =>
    cases n with
    | head => contradiction
    | single a h' n => rw [ih n]
    | pair => contradiction
  | pair a h m ih =>
    cases n with
    | single => contradiction
    | pair a h' n => rw [ih n]

lemma Match.disjoint (hp : p.Prime) (m : Match p u w) : ¬ Upper p w := by
  have no : ¬ p ∣ 0+1 := hp.not_dvd_one
  induction m with
  | head b l h =>
    rintro ⟨_,n⟩
    cases n
    contradiction
  | single a h m ih =>
    rintro ⟨_,n⟩
    cases n with
    | single _ _ n => exact ih ⟨_,n⟩
    | _ => contradiction
  | pair a h m ih =>
    rintro ⟨_,n⟩
    cases n with
    | pair _ _ n => exact ih ⟨_,n⟩
    | _ => contradiction

lemma Match.size (m : Match p u w) :
    u.length = w.length + 1 ∧ weight u = weight w := by
  induction m <;> simp_all [weight, Nat.add_comm, Nat.add_left_comm]

def digit (p a : ℕ) := if a = 0 then 0 else if p ∣ a+1 then 2 else 1

def priority (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::l => digit p a * 3^l.length + priority p l

lemma bound (l : List ℕ) : priority p l < 3^l.length := by
  induction l with
  | nil => simp [priority]
  | cons a l ih =>
    rw [priority,List.length_cons,pow_succ]
    unfold digit
    split_ifs <;> omega

lemma bdZero (l : List ℕ) (f : List ℕ → G)
    (h : ∀ t : List ℕ, t.length+1 = l.length → weight t = weight l → f t = 0) :
    boundary f l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [bd,h (merge a b::l) rfl (by simp [weight,merge]; omega),smul_zero,
        ih (fun t => f (a::t)) (fun t ht hw => h (a::t) (by simp only [List.length_cons] at *; omega) (by simp [weight] at *; omega)),sub_zero]


lemma upper_cases (h : Upper p u) :
    (∃ t, u = 0::t) ∨ ∃ b t, u = b::t ∧ p ∣ b+1 ∧ Upper p t := by
  obtain ⟨_,m⟩ := h
  cases m with
  | single b hb m => exact .inr ⟨_,_,rfl,hb,_,m⟩
  | _ => exact .inl ⟨_,rfl⟩

lemma pairMerge (hp : p.Prime) (a : ℕ) (ha : p ∣ a+2) (h : Upper p u) :
    ∃ b t, u = b::t ∧ Upper p (0::merge a b::t) := by
  rcases upper_cases h with ⟨t,rfl⟩ | ⟨b,t,rfl,hb,w,m⟩
  · refine ⟨_,_,rfl,_,.head _ _ ?_⟩
    rw [show merge a 0+2 = a+2+1 by unfold merge; omega,Nat.dvd_add_right ha]
    exact hp.not_dvd_one
  · refine ⟨_,_,rfl,_,.pair _ ?_ m⟩
    rw [show merge a b+2 = a+2+(b+1) by unfold merge; omega]
    exact dvd_add ha hb

def Earlier (p : ℕ) (w : List ℕ) (f : List ℕ → G) : Prop :=
  ∀ t : List ℕ, t.length = w.length → Upper p t ∨ priority p t < priority p w → f t = 0

lemma singleMerge (hp : p.Prime) (a : ℕ) (ha : p ∣ a+1) (m : Match p u w)
    (f : List ℕ → G) (hf : Earlier p (a::w) f) :
    ∃ b t, u = b::t ∧ f (merge a b::t) = 0 := by
  have hl := m.size.1
  rcases upper_cases (show Upper p u from ⟨_,m⟩) with ⟨t,rfl⟩ | ⟨b,t,rfl,hb,v,n⟩
  · simp only [List.length_cons,Nat.succ.injEq] at hl
    refine ⟨_,_,rfl,hf _ (by simp [hl]) (.inr ?_)⟩
    have hne : a ≠ 0 := by rintro rfl; exact hp.not_dvd_one ha
    have nd : ¬ p ∣ merge a 0 + 1 := by
      rw [show merge a 0 + 1 = a+1+1 by unfold merge; omega,Nat.dvd_add_right ha]
      exact hp.not_dvd_one
    have h := bound (p := p) t
    rw [priority,priority,digit,digit,ite_eq_right (show merge a 0 ≠ 0 by simp [merge]),
      ite_eq_right nd,ite_eq_right hne,ite_eq_left ha,hl]
    rw [hl] at h
    omega
  · refine ⟨_,_,rfl,hf _ hl (.inl ⟨_,.single _ ?_ n⟩)⟩
    rw [show merge a b+1 = a+1+(b+1) by unfold merge; omega]
    exact dvd_add ha hb

def UnitsAt (p : ℕ) (G : Type*) [AddCommGroup G] :=
  ∀ m : ℕ, ¬p ∣ m → Function.Bijective (fun x : G => m • x)

lemma triangular (hp : p.Prime) (hg : UnitsAt p G) (m : Match p u w) :
    ∃ e : G ≃+ G, ∀ f : List ℕ → G, Earlier p w f → boundary f u = e (f w) := by
  induction m with
  | head b l h =>
    refine ⟨AddEquiv.ofBijective ((b+2) • AddMonoidHom.id G) (hg _ h),?_⟩
    intro f hf
    rw [bd,bdZero _ _ (by
      intro t ht _
      apply hf
      · simp only [List.length_cons] at *
        omega
      right
      have eq : t.length = l.length := by simp_all only [List.length_cons,Nat.succ.injEq]
      have hlt := bound (p := p) t
      simp only [priority,digit,ite_true,ite_eq_right (Nat.succ_ne_zero b),ite_eq_right h,eq] at *
      omega),sub_zero,shuffles,Nat.choose_one_right,merge,zero_add,
      show 0+1+(b+1) = b+2 by omega]
    rw [zero_add]
    rfl
  | single a ha m ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨e.trans (AddEquiv.neg G),?_⟩
    intro f hf
    obtain ⟨b,t,rfl,hz⟩ := singleMerge hp a ha m f hf
    rw [bd,hz,smul_zero,zero_sub,he _ (by
      intro l hl h
      apply hf _ (by simp [hl])
      rcases h with ⟨_,n⟩|h
      · exact .inl ⟨_,.single _ ha n⟩
      · right
        simp [priority,hl,h])]
    rfl
  | pair a ha m ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨e,?_⟩
    intro f hf
    obtain ⟨b,t,rfl,hz⟩ := pairMerge hp a ha ⟨_,m⟩
    have hl := m.size.1
    have hm : p ∣ merge 0 a+1 := by simpa [merge] using ha
    simp only [List.length_cons] at hl
    rw [bd,bd _ a b t,hf _ (by simp only [List.length_cons]; omega) (.inl ⟨_,.single _ hm m⟩),
      hf _ (by simp only [List.length_cons]; omega) (.inl hz),smul_zero,smul_zero,
      zero_sub,zero_sub,neg_neg]
    apply he (fun l => f (0::a::l))
    intro l hl h
    apply hf _ (by simp [hl])
    rcases h with ⟨_,n⟩|h
    · exact .inl ⟨_,.pair _ ha n⟩
    · right
      simp [priority,hl,h]


lemma bdSub (f g : List ℕ → G) (u : List ℕ) :
    boundary (f-g) u = boundary f u - boundary g u := by
  simpa only [one_smul] using! boundary_linearity f g 1 u

lemma normalizeUpper (hp : p.Prime) (hg : UnitsAt p G) (f : List ℕ → G) (k : ℕ) :
    ∃ g : List ℕ → G, ∀ u w, Match p u w → priority p w < k → boundary g u = f u := by
  classical
  induction k with
  | zero => exact ⟨0,fun _ _ _ h => by omega⟩
  | succ k ih =>
    obtain ⟨g,good⟩ := ih
    have step (w : List ℕ) :
        ∃ x : G, ((Upper p w ∨ priority p w < k) → x = 0) ∧
          ∀ u, Match p u w → priority p w = k →
            ∀ d : List ℕ → G, Earlier p w d → d w = x →
              boundary d u = boundary g u - f u := by
      by_cases h : ∃ u, Match p u w ∧ priority p w = k
      · obtain ⟨u,m,r⟩ := h
        obtain ⟨e,he⟩ := triangular hp hg m
        refine ⟨e.symm (boundary g u - f u),?_,?_⟩
        · rintro (hu|hl)
          · exact (m.disjoint hp hu).elim
          · omega
        intro v n _ d hd eq
        rw [n.unique hp m,he d hd,eq,AddEquiv.apply_symm_apply]
      · exact ⟨0,fun _ => rfl,fun u m r => (h ⟨u,m,r⟩).elim⟩
    choose d hd using step
    refine ⟨g-d,?_⟩
    intro u w m r
    have early : Earlier p w d := by
      intro t _ ht
      exact (hd t).1 (ht.imp_right fun _ => by omega)
    rw [bdSub]
    by_cases eq : priority p w = k
    · rw [(hd w).2 u m eq d early rfl,sub_sub_cancel]
    · have lt : priority p w < k := by omega
      obtain ⟨e,he⟩ := triangular hp hg m
      rw [good u w m lt,he d early,(hd w).1 (.inr lt),map_zero,sub_zero]

inductive Critical (p : ℕ) : List ℕ → Prop
  | empty : Critical p []
  | last : Critical p [0]
  | single {u : List ℕ} (a : ℕ) (h : p ∣ a+1) (m : Critical p u) : Critical p (a::u)
  | pair {u : List ℕ} (a : ℕ) (h : p ∣ a+2) (m : Critical p u) : Critical p (0::a::u)

lemma classify (w : List ℕ) : Critical p w ∨ Upper p w ∨ ∃ u, Match p u w := by
  match w with
  | [] => exact .inl .empty
  | [0] => exact .inl .last
  | 0::b::l =>
    by_cases h : p ∣ b+2
    · rcases classify l with m | ⟨_,m⟩ | ⟨_,m⟩
      · exact .inl (.pair b h m)
      · exact .inr (.inl ⟨_,.pair b h m⟩)
      · exact .inr (.inr ⟨_,.pair b h m⟩)
    · exact .inr (.inl ⟨_,.head b l h⟩)
  | (a+1)::l =>
    by_cases h : p ∣ a+2
    · rcases classify l with m | ⟨_,m⟩ | ⟨_,m⟩
      · exact .inl (.single _ h m)
      · exact .inr (.inl ⟨_,.single _ h m⟩)
      · exact .inr (.inr ⟨_,.single _ h m⟩)
    · exact .inr (.inr ⟨_,.head a l h⟩)


lemma critical_bound (hp : p.Prime) (c : Critical p w) (h : p ∣ weight w) :
    p*w.length ≤ 2*weight w ∧
    (p*w.length = 2*weight w → ∃ n, w = alternating p n) := by
  have t := hp.two_le
  induction c with
  | empty => exact ⟨le_rfl,fun _ => ⟨0,rfl⟩⟩
  | last => exact (hp.not_dvd_one (by simpa [weight] using h)).elim
  | @single l a ha m ih =>
    rw [show weight (a::l) = a+1 + weight l by simp [weight], Nat.dvd_add_right ha] at h
    have b := (ih h).1
    have d := Nat.le_of_dvd (by omega) ha
    rw [List.length_cons,Nat.mul_succ,show weight (a::l) = a+1 + weight l by simp [weight]]
    exact ⟨by omega,fun _ => by omega⟩
  | @pair l a ha m ih =>
    have eq : weight (0::a::l) = a+2 + weight l := by simp [weight]; omega
    rw [eq,Nat.dvd_add_right ha] at h
    obtain ⟨b,e⟩ := ih h
    have d := Nat.le_of_dvd (by omega) ha
    rw [List.length_cons,List.length_cons,Nat.mul_succ,Nat.mul_succ,eq]
    refine ⟨by omega,fun he => ?_⟩
    obtain ⟨n,rfl⟩ := e (by omega)
    exact ⟨n+1,by rw [alternating,show p-2 = a by omega]⟩

lemma detectUpper (x : G) (n : ℕ) (m : Match p u w) : detect p x n u = 0 := by
  induction m generalizing n with
  | head b l h =>
    cases n with
    | zero => rfl
    | succ n =>
      have ne : 0+1+(b+1) ≠ p := by intro e; exact h (by rw [show b+2 = p by omega])
      simp [detect,factor,ne]
  | @single u w a ha m ih =>
    have d := Nat.le_of_dvd (by omega) ha
    cases n with
    | zero => rfl
    | succ n =>
      cases u with
      | nil => rfl
      | cons b l => simp [detect,factor,show a+1+(b+1) ≠ p by omega]
  | pair a ha m ih =>
    cases n with
    | zero => rfl
    | succ n => rw [detect,ih,smul_zero]


lemma vanish (hp : p.Prime) (hg : UnitsAt p G) (f : List ℕ → G) (N L : ℕ)
    (hc : ∀ u : List ℕ, u.length = L+1 → weight u = N → boundary f u = 0)
    (hu : ∀ w : List ℕ, w.length = L → weight w = N → Critical p w ∨ Upper p w → f w = 0)
    (w : List ℕ) (hl : w.length = L) (hw : weight w = N) : f w = 0 := by
  let d := fun t => if weight t = N then f t else 0
  suffices H : ∀ k, ∀ t : List ℕ, t.length = L → priority p t < k → d t = 0 by
    simpa [d,hw] using H _ w hl (bound (p := p) w)
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro t ht hr
    by_cases h : weight t = N
    · rcases classify (p := p) t with c | v | ⟨u,m⟩
      · simp [d,h,hu t ht h (.inl c)]
      · simp [d,h,hu t ht h (.inr v)]
      obtain ⟨e,he⟩ := triangular hp hg m
      have early : Earlier p t d := by
        intro l eq a
        rcases a with v|lt
        · unfold d
          split
          · exact hu _ (eq.trans ht) (by assumption) (.inr v)
          · rfl
        · exact ih _ (eq.trans ht) (by omega)
      have eq := m.size.2.trans h
      have z := bdZero u (d-f) (by
        intro s _ hs
        simp [d,hs.trans eq])
      rw [bdSub,hc _ (by rw [m.size.1,ht]) eq,sub_zero,he d early] at z
      exact e.injective (z.trans (map_zero e).symm)
    · simp [d,h]

/-- In bidegree (2n,pn) the detector generates modulo coboundaries,
for any p-local additive coefficients. -/
theorem generated (hp : p.Prime) (hg : UnitsAt p G) (n : ℕ) (f : List ℕ → G)
    (hc : ∀ u : List ℕ, u.length = 2*n+1 → weight u = p*n → boundary f u = 0) :
    ∃ (g : List ℕ → G) (x : G), ∀ w : List ℕ, w.length = 2*n → weight w = p*n →
      f w = boundary g w + detect p x n w := by
  obtain ⟨g,hg'⟩ := normalizeUpper hp hg f (3^(2*n))
  let x := (f-boundary g) (alternating p n)
  let d := f-boundary g-detect p x n
  refine ⟨g,x,?_⟩
  intro w hl hw
  suffices h : d w = 0 by
    simp only [d,Pi.sub_apply,sub_eq_zero] at h
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  apply vanish hp hg d (p*n) (2*n) _ _ w hl hw
  · intro u hu e
    unfold d
    rw [bdSub,bdSub,twice,closed hp,hc _ hu e,sub_zero,sub_zero]
  · intro t ht e c
    rcases c with c|⟨v,m⟩
    · obtain ⟨j,rfl⟩ := (critical_bound hp c (by rw [e]; exact dvd_mul_right _ _)).2
        (by rw [ht,e,Nat.mul_left_comm])
      have := (alternating_size hp j).1
      have eq : j = n := by omega
      subst j
      exact sub_eq_zero.mpr (pairing hp n x).symm
    · have r := bound (p := p) v
      have s := m.size.1
      have lt := r.trans_le (Nat.pow_le_pow_right (by decide : 0 < 3)
        (show v.length ≤ 2*n by omega))
      simp [d,hg' t v m lt,detectUpper x n m]


open Finsupp

abbrev Chains (G : Type*) [AddCommGroup G] := List ℕ →₀ G

def diff : Chains G →+ Chains G :=
  liftAddHom (boundary singleAddHom)

variable {M : Type*} [AddCommGroup M]

lemma mapBd (z : G →+ M) (f : List ℕ → G) (u : List ℕ) :
    z (boundary f u) = boundary (fun t => z (f t)) u := by
  induction u generalizing f with
  | nil => exact map_zero z
  | cons a l ih =>
    cases l with
    | nil => exact map_zero z
    | cons b l =>
      rw [bd,bd _ a b l,map_sub,map_nsmul,ih (fun t => f (a::t))]

lemma adjoint (f : List ℕ → G →+ M) : liftAddHom (boundary f) =
    (liftAddHom f).comp diff := by
  apply liftAddHom.symm.injective
  rw [AddEquiv.symm_apply_apply]
  funext l
  ext x
  rw [liftAddHom_symm_apply_apply,AddMonoidHom.comp_apply,diff,liftAddHom_apply_single]
  let ev : (G →+ Chains G) →+ M :=
    { toFun := fun h => liftAddHom f (h x)
      map_zero' := by simp
      map_add' := by intros; simp }
  let ev' : (G →+ M) →+ M :=
    { toFun := fun h => h x
      map_zero' := rfl
      map_add' := by intros; rfl }
  change ev' (boundary f l) = ev (boundary singleAddHom l)
  rw [mapBd,mapBd]
  have e : ∀ t, ev (singleAddHom t) = ev' (f t) := fun t => liftAddHom_apply_single f t x
  simp only [e]

lemma dualUnits (hg : UnitsAt p G) : UnitsAt p (G →+ M) := by
  intro n hn
  let e := AddEquiv.ofBijective (n • AddMonoidHom.id G) (hg _ hn)
  have eq (f : G →+ M) (x : G) : (n • f) x = f (e x) := by
    change n • f x = f (n • x)
    rw [map_nsmul]
  constructor
  · intro f g h
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [← eq,← eq]
    exact DFunLike.congr_fun h y
  · intro f
    refine ⟨f.comp e.symm.toAddMonoidHom,?_⟩
    ext x
    rw [eq]
    simp

def evalChain (p n : ℕ) : Chains G →+ G :=
  liftAddHom (detect p (AddMonoidHom.id G) n)

lemma eval_natural (f : G →+ M) (n : ℕ) :
    liftAddHom (detect p f n) = f.comp (evalChain p n) := by
  apply liftAddHom.symm.injective
  rw [AddEquiv.symm_apply_apply]
  funext l
  ext x
  rw [liftAddHom_symm_apply_apply,AddMonoidHom.comp_apply,evalChain,liftAddHom_apply_single]
  induction n generalizing l with
  | zero => cases l <;> simp [detect]
  | succ n ih =>
    rcases l with _|⟨a,_|⟨b,l⟩⟩ <;> simp [detect,ih,map_nsmul]

lemma eval_torsion (hp : p.Prime) (n : ℕ) (z : Chains G) (hz : diff z = 0) :
    p • evalChain p (n+1) z = 0 := by
  have h := adjoint (primitive p (AddMonoidHom.id G) n)
  rw [torsion hp,map_nsmul] at h
  change (p • liftAddHom (detect p (AddMonoidHom.id G) (n+1))) z = 0
  rw [h,AddMonoidHom.comp_apply,hz,map_zero]


def Pure (p n : ℕ) (z : Chains G) : Prop :=
  ∀ w ∈ z.support, w.length = 2*n ∧ weight w = p*n

/-- Every map killing boundaries is determined on bottom cycles by
the value of the detector. -/
lemma universal (hp : p.Prime) (hg : UnitsAt p G) (n : ℕ)
    (q : Chains G →+ M) (hq : ∀ z, q (diff z) = 0) :
    ∃ x : G →+ M, ∀ z : Chains G, Pure p n z → diff z = 0 →
      q z = x (evalChain p n z) := by
  let f := liftAddHom.symm q
  have eq : liftAddHom f = q := liftAddHom.apply_symm_apply q
  have hc (u : List ℕ) : boundary f u = 0 := by
    ext x
    rw [← liftAddHom_apply_single (boundary f),adjoint,eq,AddMonoidHom.comp_apply,hq]
    rfl
  obtain ⟨g,x,h⟩ := generated hp (dualUnits hg) n f (fun u _ _ => hc u)
  refine ⟨x,?_⟩
  intro z hz hd
  have e : liftAddHom f z = liftAddHom (boundary g + detect p x n) z := by
    rw [liftAddHom_apply,liftAddHom_apply]
    apply sum_congr
    intro w hw
    rw [h w (hz w hw).1 (hz w hw).2]
    rfl
  rw [eq,map_add,adjoint,eval_natural,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,hd,
    map_zero,zero_add] at e
  exact e

lemma eval_boundary (hp : p.Prime) (n : ℕ) (z : Chains G) :
    evalChain p n (diff z) = 0 := by
  change ((liftAddHom (detect p (AddMonoidHom.id G) n)).comp diff) z = 0
  rw [← adjoint,show boundary (detect p (AddMonoidHom.id G) n) = 0 from
    funext (closed hp _ _),map_zero]
  rfl

lemma eval_single (hp : p.Prime) (n : ℕ) (x : G) :
    evalChain p n (single (alternating p n) x) = x := by
  rw [evalChain,liftAddHom_apply_single,pairing hp]
  rfl

lemma alt_cycle (hp : p.Prime) (n : ℕ) (x : G) (hx : p • x = 0) :
    diff (single (alternating p n) x) = 0 := by
  rw [diff,liftAddHom_apply_single]
  suffices h : ∀ f : List ℕ → G →+ Chains G, boundary f (alternating p n) x = 0 from
    h singleAddHom
  have t := hp.two_le
  have h : shuffles 0 (p-2) = p := by
    rw [shuffles,show 0+1+(p-2+1) = p by omega,Nat.choose_one_right]
  have h' : shuffles (p-2) 0 = p := by
    rw [shuffles,Nat.choose_symm_add,show p-2+1+(0+1) = p by omega,Nat.choose_one_right]
  have van (f : G →+ Chains G) : (p • f) x = 0 := by
    change p • f x = 0
    rw [← map_nsmul,hx,map_zero]
  induction n with
  | zero => intro; rfl
  | succ n ih =>
    intro f
    rw [alternating,bd,h,AddMonoidHom.sub_apply,van]
    cases n with
    | zero => simp [alternating,boundary]
    | succ n =>
      rw [alternating,bd,h',AddMonoidHom.sub_apply,van,← alternating.eq_2 p n,
        ih (fun l => f (0::(p-2)::l)),sub_zero,sub_zero]


theorem exact_iff (hp : p.Prime) (hg : UnitsAt p G) (n : ℕ)
    (z : Chains G) (hz : Pure p n z) (hd : diff z = 0) :
    (∃ y, diff y = z) ↔ evalChain p n z = 0 := by
  constructor
  · rintro ⟨y,rfl⟩
    exact eval_boundary hp n y
  · intro h
    let D := (diff (G := G)).range
    obtain ⟨x,hx⟩ := universal hp hg n (QuotientAddGroup.mk' D)
      (fun y => (QuotientAddGroup.eq_zero_iff _).mpr ⟨y,rfl⟩)
    have e := hx z hz hd
    rw [h,map_zero] at e
    exact (QuotientAddGroup.eq_zero_iff (N := D) z).mp e

def cycles (p n : ℕ) (G : Type*) [AddCommGroup G] : AddSubgroup (Chains G) where
  carrier := {z | Pure p n z ∧ diff z = 0}
  zero_mem' := ⟨by simp [Pure],map_zero _⟩
  add_mem' := by
    rintro x y ⟨hx,dx⟩ ⟨hy,dy⟩
    refine ⟨?_,by rw [map_add,dx,dy,zero_add]⟩
    intro w hw
    rcases Finset.mem_union.mp (support_add hw) with h|h
    · exact hx w h
    · exact hy w h
  neg_mem' := by
    rintro x ⟨hx,dx⟩
    exact ⟨by simpa only [Pure,support_neg] using hx,by rw [map_neg,dx,neg_zero]⟩

abbrev Homology (p n : ℕ) (G : Type*) [AddCommGroup G] :=
  (cycles p n G) ⧸ ((diff (G := G)).range.comap (cycles p n G).subtype)

def classOf (p n : ℕ) : (cycles p n G) →+ Homology p n G :=
  QuotientAddGroup.mk' _

lemma singleCycle (hp : p.Prime) (n : ℕ) (x : G) (hx : p • x = 0) :
    single (alternating p n) x ∈ cycles p n G := by
  refine ⟨?_,alt_cycle hp n x hx⟩
  intro w hw
  have eq := Finset.mem_singleton.mp (support_single_subset hw)
  rw [eq]
  exact alternating_size hp n


def invariant (hp : p.Prime) (n : ℕ) : Homology p n G →+ G :=
  QuotientAddGroup.lift _ ((evalChain p n).comp (cycles p n G).subtype) (by
    intro z hz
    obtain ⟨y,hy⟩ := AddMonoidHom.mem_range.mp hz
    change evalChain p n z.val = 0
    change diff y = z.val at hy
    rw [← hy,eval_boundary hp])

lemma invariant_inj (hp : p.Prime) (hg : UnitsAt p G) (n : ℕ) :
    Function.Injective (invariant (G := G) hp n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z h
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective _ z
  apply (QuotientAddGroup.eq_zero_iff y).mpr
  exact (exact_iff hp hg n y.val y.property.1 y.property.2).mpr h

theorem exponent (hp : p.Prime) (hg : UnitsAt p G) (n : ℕ) (z : Homology p (n+1) G) :
    p • z = 0 := by
  apply invariant_inj hp hg (n+1)
  rw [map_nsmul,map_zero]
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective _ z
  exact eval_torsion hp n y.val y.property.2

lemma modUnits (hp : p.Prime) : UnitsAt p (ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  intro m h
  have ne : (m : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff m p).mp h
  simp only [nsmul_eq_mul]
  exact ⟨fun _ _ h => mul_left_cancel₀ ne h,fun x => ⟨x / m,mul_div_cancel₀ x ne⟩⟩

def modEquiv (hp : p.Prime) (n : ℕ) : Homology p n (ZMod p) ≃+ ZMod p :=
  AddEquiv.ofBijective (invariant hp n) ⟨invariant_inj hp (modUnits hp) n,by
    intro x
    have hx : p • x = 0 := by simp [nsmul_eq_mul]
    exact ⟨classOf p n ⟨_,singleCycle hp n x hx⟩,eval_single hp n x⟩⟩

/-- Pair a chain with the two detectors after restricting to the
ordered open product of the left and right configurations. A cut at
the wrong weight contributes zero by the support of the detectors. -/
def cutValue (p n : ℕ) (z : Chains (ZMod p)) : ZMod p :=
  z.sum fun w x =>
    (detect p (1 : ZMod p) n (w.take (2*n)) *
      detect p (1 : ZMod p) 1 (w.drop (2*n))) * x

lemma detect_apply (n : ℕ) (w : List ℕ) (x : ZMod p) :
    detect p (AddMonoidHom.id (ZMod p)) n w x = detect p 1 n w * x := by
  induction n generalizing w with
  | zero => cases w <;> simp [detect]
  | succ n ih =>
    rcases w with _|⟨a,_|⟨b,l⟩⟩ <;> simp [detect,ih,mul_assoc]

lemma cut_eval (n : ℕ) (z : Chains (ZMod p)) (hz : Pure p (n+1) z) :
    cutValue p n z = evalChain p (n+1) z := by
  unfold cutValue evalChain
  rw [liftAddHom_apply]
  apply sum_congr
  intro w hw
  have len := (hz w hw).1
  have lt : (w.take (2*n)).length = 2*n := by rw [List.length_take]; omega
  rw [detect_apply,← deconcat n _ _ lt,List.take_append_drop]

lemma cut_inj (hp : p.Prime) (n : ℕ) (z : cycles p (n+1) (ZMod p))
    (h : cutValue p n z.val = 0) : classOf p (n+1) z = 0 := by
  rw [cut_eval n _ z.property.1] at h
  apply (modEquiv hp (n+1)).injective
  rw [map_zero]
  exact h


end Columns
end IndexGeometry.TOP05.JamesBonds

namespace IndexGeometry.TOP05.JamesColumnCohomology
open JamesBonds JamesSplittingSpec TriangleSpec

def Comparison : Prop :=
  ∀ [Preadditive CatSp] (p : ℕ), p.Prime →
  ∀ (n : ℕ) (h : IsCGWH (power (p*(n+1)) 1))
    (G : Type) [AddCommGroup G] (hG : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB G)),
    Columns.UnitsAt p G →
    Nonempty ((L.obj (Sequential.suspensionSpectrumOf ⟨power (p*(n+1)) 1,h⟩) ⟶
      susp ((n+1)*(p*2-2)) (OrthogonalSpec.restrict (EMSpec.HSp hG))) ≃+
      Columns.Homology p (n+1) G)

theorem ofComparison (comp : Comparison) : JamesColumnCohomologySpec.result := by
  intro a p hp n h
  constructor
  · intro G _ hG hg f
    obtain ⟨e⟩ := comp p hp n h G hG hg
    apply e.injective
    rw [map_nsmul,map_zero]
    exact Columns.exponent hp hg n _
  · intro hG
    obtain ⟨e⟩ := comp p hp n h (ZMod p) hG (Columns.modUnits hp)
    exact ⟨(Columns.modEquiv hp (n+1)).symm.trans e.symm⟩

end IndexGeometry.TOP05.JamesColumnCohomology

namespace IndexGeometry.TOP05.JamesBonds.Charts.Shape
variable {n k : ℕ}

def word (b : Shape n k) := List.ofFn (fun j => b.size j - 1)

lemma word_weight (b : Shape n k) : Columns.weight b.word = n := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv b.col)
  rw [Fintype.card_sigma,Fintype.card_fin] at h
  unfold Columns.weight word
  rw [List.map_ofFn,Fin.sum_ofFn]
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro j _
  exact Nat.sub_add_cancel (size_pos b j)

lemma word_injective : Function.Injective (word (n := n) (k := k)) := by
  intro b c h
  have e : ∀ j, {i // b.col i = j} ≃ {i // c.col i = j} := by
    intro j
    have he : b.size j - 1 = c.size j - 1 := congrFun (List.ofFn_injective h) j
    apply Fintype.equivOfCardEq
    change b.size j = c.size j
    have := b.size_pos j
    have := c.size_pos j
    omega
  let σ := Equiv.ofFiberEquiv e
  have he : c.col ∘ σ = b.col := funext (Equiv.ofFiberEquiv_map e)
  have hm : Monotone (c.col ∘ σ) := he.symm ▸ b.mono
  have he' : c.col ∘ σ = c.col ∘ Equiv.refl _ :=
    Tuple.unique_monotone hm c.mono
  have eq : b.col = c.col := he.symm.trans he'
  cases b
  cases c
  congr

lemma realize (v : Fin k → ℕ) (hv : ∑ j, (v j + 1) = n) :
    ∃ b : Shape n k, b.word = List.ofFn v := by
  let A := Σ j, Fin (v j + 1)
  have hA : Fintype.card A = n := by simp [A,hv]
  let e : Fin n ≃ A := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hA])
  let f : Fin n → Fin k := fun i => (e i).1
  let g := (Tuple.sort f).trans e
  let b : Shape n k := ⟨f ∘ Tuple.sort f, Tuple.monotone_sort f,by
    intro j
    obtain ⟨i,h⟩ := g.surjective ⟨j,0⟩
    exact ⟨i,congrArg Sigma.fst h⟩⟩
  refine ⟨b,congrArg List.ofFn (funext fun j => ?_)⟩
  let t : Fin (v j+1) → {i // b.col i = j} :=
    fun x => ⟨g.symm ⟨j,x⟩,congrArg Sigma.fst (g.apply_symm_apply ⟨j,x⟩)⟩
  have bij : Function.Bijective t := by
    constructor
    · intro x y he
      exact eq_of_heq (Sigma.mk.inj (g.symm.injective (congrArg Subtype.val he))).2
    · rintro ⟨i,hi⟩
      change (g i).1 = j at hi
      subst j
      exact ⟨(g i).2,Subtype.ext (g.symm_apply_apply i)⟩
  have eq : v j + 1 = b.size j := by
    simpa only [Fintype.card_fin,size] using Fintype.card_congr (Equiv.ofBijective t bij)
  change b.size j - 1 = v j
  omega

def wordEquiv (n k : ℕ) :
    Shape n k ≃ {w : List ℕ // w.length = k ∧ Columns.weight w = n} :=
  Equiv.ofBijective (fun b => ⟨b.word,by simp [word],b.word_weight⟩) (by
    constructor
    · exact fun _ _ h => word_injective (congrArg Subtype.val h)
    · rintro ⟨w,rfl,hw⟩
      have h : ∑ j, (w.get j + 1) = n := by
        rw [← Fin.sum_ofFn]
        change (List.ofFn (Nat.succ ∘ w.get)).sum = n
        rw [← List.map_ofFn,List.ofFn_get]
        exact hw
      obtain ⟨b,hb⟩ := realize w.get h
      exact ⟨b,Subtype.ext (hb.trans w.ofFn_get)⟩)


variable (b : Shape n k)

/-- Choosing the points on the left determines both height-ordered subcolumns. -/
def leftChoices (j : Fin k) (a : ℕ) :=
  Finset.powersetCard (a+1) (Finset.univ : Finset {i // b.col i = j})

lemma count_leftChoices (j : Fin k) (a c : ℕ) (h : b.size j = (a+1)+(c+1)) :
    (b.leftChoices j a).card = Columns.shuffles a c := by
  rw [leftChoices,Finset.card_powersetCard,Finset.card_univ]
  change (b.size j).choose (a+1) = _
  rw [h]
  rfl

end IndexGeometry.TOP05.JamesBonds.Charts.Shape

namespace IndexGeometry.TOP05.JamesBonds.Columns
open Finsupp
variable {G : Type*} [AddCommGroup G]

/-- Boundary evaluation uses only words of the specified bidegree. -/
lemma boundary_local (f g : List ℕ → G) (w : List ℕ)
    (h : ∀ t : List ℕ, t.length + 1 = w.length → weight t = weight w → f t = g t) :
    boundary f w = boundary g w := by
  induction w generalizing f g with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b w =>
      rw [bd,bd g a b w,h (merge a b::w) (by simp) (by
        simp only [weight,List.map_cons,List.sum_cons,merge]; omega)]
      congr 1
      apply ih
      intro t hl hw
      apply h (a::t)
      · simp only [List.length_cons] at *
        omega
      · simp only [weight,List.map_cons,List.sum_cons] at hw ⊢
        omega

def component (N k : ℕ) : Chains G →+ Chains G :=
  filterAddHom fun w : List ℕ => w.length = k ∧ weight w = N

lemma component_mem (N k : ℕ) (z : Chains G) :
    ∀ w ∈ (component N k z).support, w.length = k ∧ weight w = N := by
  intro w h
  exact (Finset.mem_filter.mp h).2

lemma component_fixed (N k : ℕ) (z : Chains G)
    (h : ∀ w ∈ z.support, w.length = k ∧ weight w = N) : component N k z = z :=
  (filter_eq_self_iff _ _).mpr (fun w hw => h w (mem_support_iff.mpr hw))

lemma component_single (N k : ℕ) (w : List ℕ) (x : G) :
    component N k (single w x) =
      if w.length = k ∧ weight w = N then single w x else 0 := by
  change filter _ _ = _
  split
  · exact filter_single_of_pos _ ‹_›
  · exact filter_single_of_neg _ ‹_›

lemma component_diff (N k : ℕ) (z : Chains G) :
    component N k (diff z) = diff (component N (k+1) z) := by
  suffices h : (component N k).comp diff = (diff (G := G)).comp (component N (k+1)) from
    DFunLike.congr_fun h z
  let f : List ℕ → G →+ Chains G := fun w => (component N k).comp (singleAddHom w)
  have e : component N k = liftAddHom f := by
    apply addHom_ext
    intro w x
    rw [liftAddHom_apply_single]
    rfl
  rw [e,← adjoint]
  apply addHom_ext
  intro w x
  rw [liftAddHom_apply_single,AddMonoidHom.comp_apply,component_single]
  split
  next h =>
    rw [diff,liftAddHom_apply_single]
    refine DFunLike.congr_fun (boundary_local f singleAddHom w ?_) x
    intro t hl hw
    apply AddMonoidHom.ext; intro y
    change component N k (single t y) = single t y
    rw [component_single,ite_eq_left ⟨by omega,hw.trans h.2⟩]
  next h =>
    have e' : boundary f w = boundary 0 w := by
      apply boundary_local
      intro t hl hw
      apply AddMonoidHom.ext; intro y
      change component N k (single t y) = 0
      rw [component_single,ite_eq_right (fun he => h ⟨by omega,hw.symm.trans he.2⟩)]
    have zero : boundary (0 : List ℕ → G →+ Chains G) w = 0 := by
      simpa [Pi.zero_def] using boundary_smul (0 : List ℕ → G →+ Chains G) 0 w
    rw [e',zero,map_zero]
    rfl

lemma diff_diff (z : Chains G) : diff (diff z) = 0 := by
  change ((liftAddHom (boundary singleAddHom)).comp diff) z = 0
  rw [← adjoint,show boundary (boundary (singleAddHom : List ℕ → G →+ Chains G)) = 0 from
    funext (twice _),map_zero]
  rfl

end IndexGeometry.TOP05.JamesBonds.Columns

namespace IndexGeometry.TOP05.JamesBonds.Columns

/-- A decreasing open filtration in complementary grading.
A k j denotes cohomology in degree 2N-j on the kth open set relative
to the label locus. R k j is the contribution relative to the next open set. -/
structure Filtration (N : ℕ) where
  A : ℕ → ℕ → ModuleCat.{0} ℤ
  R : ℕ → ℕ → ModuleCat.{0} ℤ
  forget : ∀ k j, R k j →+ A k j
  res : ∀ k j, A k j →+ A (k+1) j
  δ : ∀ k j, A (k+1) (j+1) →+ R k j
  atA : ∀ k j x, res k j x = 0 ↔ ∃ y, forget k j y = x
  atNext : ∀ k j x, δ k j x = 0 ↔ ∃ y, res k (j+1) y = x
  atR : ∀ k j x, forget k j x = 0 ↔ ∃ y, δ k j y = x
  off : ∀ k j, k ≠ j → ∀ x : R k j, x = 0
  stop : ∀ k j, N < k → ∀ x : A k j, x = 0

namespace Filtration
variable {N : ℕ} (F : Filtration N)

lemma vanish (k j : ℕ) (lt : j < k) (x : F.A k j) : x = 0 := by
  by_cases h : N < k
  · exact F.stop k j h x
  have e := vanish (k+1) j (by omega) (F.res k j x)
  obtain ⟨y,rfl⟩ := (F.atA _ _ _).mp e
  rw [F.off _ _ lt.ne' y,map_zero]
termination_by N + 1 - k
decreasing_by omega

lemma onto (k : ℕ) : Function.Surjective (F.forget k k) :=
  fun x => (F.atA k k x).mp (F.vanish _ _ (by omega) _)

lemma res_inj (k j : ℕ) (ne : k ≠ j) : Function.Injective (F.res k j) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := (F.atA k j x).mp hx
  rw [F.off k j ne y,map_zero]

def restrictTo (j : ℕ) : ∀ k, F.A 0 j →+ F.A k j
  | 0 => AddMonoidHom.id _
  | k+1 => (F.res k j).comp (restrictTo j k)

lemma restrict_inj (j k : ℕ) (le : k ≤ j) :
    Function.Injective (F.restrictTo j k) := by
  induction k with
  | zero => exact Function.injective_id
  | succ k ih =>
    exact (F.res_inj k j (by omega)).comp (ih (by omega))

lemma restrict_surj (j k : ℕ) (le : k ≤ j) :
    Function.Surjective (F.restrictTo (j+1) k) := by
  induction k with
  | zero => exact Function.surjective_id
  | succ k ih =>
    have hs : Function.Surjective (F.res k (j+1)) :=
      fun x => (F.atNext k j x).mp (F.off k j (by omega) _)
    exact hs.comp (ih (by omega))

lemma image (j : ℕ) (x : F.A (j+1) (j+1)) :
    x ∈ (F.restrictTo (j+1) (j+1)).range ↔ F.δ j j x = 0 := by
  rw [F.atNext]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨F.restrictTo (j+1) j y,rfl⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := F.restrict_surj j j le_rfl y
    exact ⟨z,rfl⟩

/-- Relative coordinates extended to the direct sum by projection.
The incidence formula is imposed only on consecutive relative groups. -/
structure Coordinates (G : Type) [AddCommGroup G] where
  read : ∀ k, F.R k k →+ Chains G
  write : ∀ k, Chains G →+ F.R k k
  left : ∀ k x, write k (read k x) = x
  right : ∀ k z, read k (write k z) = component N k z
  incidence : ∀ k x, read k (F.δ k k (F.forget (k+1) (k+1) x)) = diff (read (k+1) x)

namespace Coordinates
variable {G : Type} [AddCommGroup G] {F : Filtration N} (C : F.Coordinates G)

lemma read_inj (k : ℕ) : Function.Injective (C.read k) :=
  Function.LeftInverse.injective (C.left k)

lemma kernel (k : ℕ) (x : F.R k k) :
    F.forget k k x = 0 ↔ ∃ y, diff y = C.read k x := by
  rw [F.atR]
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨b,rfl⟩ := F.onto (k+1) a
    exact ⟨_,(C.incidence k b).symm⟩
  · rintro ⟨y,hy⟩
    refine ⟨F.forget _ _ (C.write (k+1) y),C.read_inj k ?_⟩
    rw [C.incidence,C.right,← component_diff,hy,← C.right,C.left]

lemma image_iff (k : ℕ) (x : F.R (k+1) (k+1)) :
    F.forget _ _ x ∈ (F.restrictTo (k+1) (k+1)).range ↔ diff (C.read (k+1) x) = 0 := by
  rw [F.image,← C.incidence, map_eq_zero_iff _ (C.read_inj k)]

end Coordinates
end Filtration
end IndexGeometry.TOP05.JamesBonds.Columns

namespace IndexGeometry.TOP05.JamesBonds.Columns.Filtration.Coordinates

variable {p n : ℕ} {G : Type} [AddCommGroup G]
  {F : Filtration (p*n)} (C : F.Coordinates G)

lemma read_write_cycle (z : cycles p n G) :
    C.read (2*n) (C.write (2*n) z.val) = z.val := by
  rw [C.right]
  exact component_fixed _ _ _ z.property.1

lemma extends_cycle (hn : 0 < n) (z : cycles p n G) :
    F.forget _ _ (C.write (2*n) z.val) ∈ (F.restrictTo (2*n) (2*n)).range := by
  have step (k : ℕ) (hk : 2*n = k+1) :
      F.forget _ _ (C.write (k+1) z.val) ∈ (F.restrictTo (k+1) (k+1)).range := by
    rw [C.image_iff,← hk,C.read_write_cycle]
    exact z.property.2
  exact (show ∀ j, 2*n = j →
    F.forget _ _ (C.write j z.val) ∈ (F.restrictTo j j).range from by
      rintro (_|j) h
      · omega
      · exact step j h) _ rfl

def toImage (hn : 0 < n) :
    cycles p n G →+ (F.restrictTo (2*n) (2*n)).range :=
  ((F.forget (2*n) (2*n)).comp ((C.write (2*n)).comp (cycles p n G).subtype)).codRestrict _
    (C.extends_cycle hn)

lemma kernel_toImage (hn : 0 < n) (z : cycles p n G) :
    C.toImage hn z = 0 ↔ ∃ y, diff y = z.val := by
  rw [← Subtype.coe_inj]
  change F.forget _ _ (C.write (2*n) z.val) = 0 ↔ _
  rw [C.kernel,C.read_write_cycle]

lemma toImage_surj (hn : 0 < n) : Function.Surjective (C.toImage hn) := by
  intro x
  obtain ⟨b,hb⟩ := F.onto (2*n) x.val
  have cycle : diff (C.read (2*n) b) = 0 := by
    have hi : F.forget _ _ b ∈ (F.restrictTo (2*n) (2*n)).range := hb.symm ▸ x.property
    suffices h : ∀ j, 0 < j → ∀ y : F.R j j,
        F.forget _ _ y ∈ (F.restrictTo j j).range → diff (C.read j y) = 0 from
      h _ (by omega) _ hi
    rintro (_|j) hj y hy
    · omega
    · exact (C.image_iff j y).mp hy
  have pure : Pure p n (C.read (2*n) b) := by
    have h := component_mem (p*n) (2*n) (C.read (2*n) b)
    rw [← C.right,C.left] at h
    exact h
  refine ⟨⟨C.read (2*n) b,pure,cycle⟩,Subtype.ext ?_⟩
  change F.forget _ _ (C.write _ (C.read _ b)) = x.val
  rw [C.left,hb]

def descend (hn : 0 < n) :
    Homology p n G →+ (F.restrictTo (2*n) (2*n)).range :=
  QuotientAddGroup.lift _ (C.toImage hn)
    (fun z hz => (C.kernel_toImage hn z).mpr (AddMonoidHom.mem_range.mp hz))

lemma descend_bij (hn : 0 < n) : Function.Bijective (C.descend hn) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    apply (QuotientAddGroup.eq_zero_iff z).mpr
    exact (C.kernel_toImage hn z).mp hx
  · intro x
    obtain ⟨z,hz⟩ := C.toImage_surj hn x
    exact ⟨classOf p n z,hz⟩

/-- The positive length part of the cellular calculation. -/
def compute (hn : 0 < n) : F.A 0 (2*n) ≃+ Homology p n G :=
  (AddMonoidHom.ofInjective (F.restrict_inj (2*n) (2*n) le_rfl)).trans
    (AddEquiv.ofBijective _ (C.descend_bij hn)).symm

end IndexGeometry.TOP05.JamesBonds.Columns.Filtration.Coordinates

namespace IndexGeometry.TOP05.JamesBonds.Charts.Relative
open OrdinarySpec HomologicalComplex Opposite P202Specs.ChainLES
open Columns
variable (n k : ℕ) (G : Type) [AddCommGroup G]

lemma beyond (j : ℕ) (hk : n < k) (x : absolute n k G j) : x = 0 := by
  let X := piece n k 1
  have e : ContinuousMap.id X = ContinuousMap.const X X.point :=
    ContinuousMap.ext (fun t => terminal hk t)
  have h : (ContinuousMap.id X).HomotopicRel (ContinuousMap.const X X.point) {X.point} :=
    by rw [e]; exact ContinuousMap.HomotopicRel.refl _
  have z := (Ordinary.contractibleGroups X h G (deg n j)).2
  exact (ModuleCat.subsingleton_of_isZero z).elim x 0

lemma element_exact {S : ShortComplex (ModuleCat.{0} ℤ)} (h : S.Exact) (x : S.X₂) :
    S.g x = 0 ↔ ∃ y, S.f y = x :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp h x

def filtration (h : Concentrated n G) : Filtration n where
  A k j := absolute n k G j
  R k j := relative n k G j
  forget k j := (homologyMap (dual n k G).f (deg n j)).hom.toAddMonoidHom
  res k j := (homologyMap (dual n k G).g (deg n j)).hom.toAddMonoidHom
  δ k j := ((short n k G).δ _ _ (adjacent n j)).hom.toAddMonoidHom
  atA k j x := element_exact ((short n k G).homology_exact₂ (deg n j)) x
  atNext k j x := element_exact ((short n k G).homology_exact₃ _ _ (adjacent n j)) x
  atR k j x := element_exact ((short n k G).homology_exact₁ _ _ (adjacent n j)) x
  off := h
  stop k j := beyond n k G j

end IndexGeometry.TOP05.JamesBonds.Charts.Relative

namespace IndexGeometry.TOP05.JamesBonds.Charts.Relative
open OrdinarySpec HomologicalComplex Opposite JamesSplittingSpec Columns
open P202Specs.RelativeSingularChains

def zeroEquiv (n r : ℕ) : piece n 0 r ≃ power n r :=
  Equiv.ofBijective (into n 0 r) ⟨into_inj n 0 r,(into_quotient n r).surjective⟩

def fromPower (n r : ℕ) : BasedMap (power n r) (piece n 0 r) := by
  let e := zeroEquiv n r
  refine ⟨⟨e.symm,(into_quotient n r).continuous_iff.mpr ?_⟩,?_⟩
  · have eq : e.symm ∘ into n 0 r = id := funext e.symm_apply_apply
    rw [eq]
    exact continuous_id
  · exact e.symm_apply_apply (piece n 0 r).point

def startIso (n r : ℕ) : red (piece n 0 r) ≅ red (power n r) where
  hom := push (into n 0 r)
  inv := push (fromPower n r)
  hom_inv_id := by
    have e : (fromPower n r).comp (into n 0 r) = .id _ := by
      ext x
      exact (zeroEquiv n r).symm_apply_apply x
    rw [Ordinary.push_comp,e,push_identity]
  inv_hom_id := by
    have e : (into n 0 r).comp (fromPower n r) = .id _ := by
      ext x
      exact (zeroEquiv n r).apply_symm_apply x
    rw [Ordinary.push_comp,e,push_identity]

abbrev reduced (X : BasedSpace.{0}) (G : Type) [AddCommGroup G] (d : ℤ) :=
  ((contra G).obj (op (red X))).homology d

def startCohomology (n j : ℕ) (G : Type) [AddCommGroup G] :
    reduced (power n 1) G (deg n j) ≃+ absolute n 0 G j :=
  ((homologyFunctor _ _ (deg n j)).mapIso
    ((contra G).mapIso (startIso n 1).op)).toLinearEquiv.toAddEquiv

lemma degree_eq {p : ℕ} (hp : p.Prime) (m : ℕ) :
    deg (p*m) (2*m) = ((m*(p*2-2) : ℕ) : ℤ) := by
  have := hp.two_le
  unfold deg
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)]
  push_cast
  ring

def ordinaryCalculation {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (G : Type) [AddCommGroup G] (h : Concentrated (p*m) G)
    (c : (filtration (p*m) G h).Coordinates G) :
    reduced (power (p*m) 1) G ((m*(p*2-2) : ℕ) : ℤ) ≃+ Homology p m G := by
  rw [← degree_eq hp m]
  exact (startCohomology (p*m) (2*m) G).trans (Filtration.Coordinates.compute c hm)

end IndexGeometry.TOP05.JamesBonds.Charts.Relative

namespace IndexGeometry.TOP05.JamesBonds.Charts.Relative
open Columns Finsupp
variable {n k : ℕ} {G : Type} [AddCommGroup G]

def encode (n k : ℕ) : (Shape n k →₀ G) →+ Columns.Chains G :=
  mapDomain.addMonoidHom Shape.word

def decode (n k : ℕ) : Columns.Chains G →+ (Shape n k →₀ G) :=
  comapDomain.addMonoidHom Shape.word_injective

lemma decode_encode (x : Shape n k →₀ G) : decode n k (encode n k x) = x := by
  ext b
  exact mapDomain_apply_of_injective Shape.word_injective x b

lemma encode_decode (n k : ℕ) (z : Columns.Chains G) :
    encode n k (decode n k z) = component n k z := by
  ext w
  by_cases h : w.length = k ∧ weight w = n
  · obtain ⟨b,hb⟩ := (Shape.wordEquiv n k).surjective ⟨w,h⟩
    have e : b.word = w := congrArg Subtype.val hb
    subst w
    change mapDomain Shape.word (decode n k z) b.word = (filter _ z) b.word
    rw [mapDomain_apply_of_injective Shape.word_injective,filter_apply,ite_eq_left h]
    rfl
  · have hw : w ∉ Set.range (Shape.word (n := n) (k := k)) := by
      rintro ⟨b,rfl⟩
      exact h ⟨by simp [Shape.word],b.word_weight⟩
    change mapDomain Shape.word (decode n k z) w = (filter (fun w : List ℕ => w.length = k ∧ weight w = n) z) w
    rw [mapDomain_of_notMem_range _ _ hw,filter_apply,ite_eq_right h]

abbrev Basis (n : ℕ) (G : Type) [AddCommGroup G] :=
  ∀ k, relative n k G k ≃+ (Shape n k →₀ G)

def incidenceMap (n k : ℕ) (G : Type) [AddCommGroup G] :
    relative n (k+1) G (k+1) →+ relative n k G k :=
  ((short n k G).δ _ _ (adjacent n k)).hom.toAddMonoidHom.comp
    (HomologicalComplex.homologyMap (dual n (k+1) G).f (deg n (k+1))).hom.toAddMonoidHom

/-- The local calculation needed for a single column type and coefficient. -/
def Incidences (B : Basis n G) : Prop :=
  ∀ k (b : Shape n (k+1)) (x : G),
    encode n k (B k (incidenceMap n k G ((B (k+1)).symm (single b x)))) =
      diff (single b.word x)

lemma on_all (B : Basis n G) (h : Incidences B) (k : ℕ)
    (x : relative n (k+1) G (k+1)) :
    encode n k (B k (incidenceMap n k G x)) = diff (encode n (k+1) (B (k+1) x)) := by
  have e : (encode n k).comp ((B k).toAddMonoidHom.comp
      ((incidenceMap n k G).comp (B (k+1)).symm.toAddMonoidHom)) =
      diff.comp (encode n (k+1)) := by
    apply addHom_ext
    intro b y
    change _ = diff (mapDomain Shape.word (single b y))
    rw [mapDomain_single]
    exact h k b y
  have t := DFunLike.congr_fun e (B (k+1) x)
  simpa only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply] using t

def coordinates (h : Concentrated n G) (B : Basis n G) (inc : Incidences B) :
    (filtration n G h).Coordinates G where
  read k := (encode n k).comp (B k).toAddMonoidHom
  write k := (B k).symm.toAddMonoidHom.comp (decode n k)
  left k x := by
    change (B k).symm (decode n k (encode n k (B k x))) = x
    rw [decode_encode]
    exact (B k).symm_apply_apply _
  right k z := by
    change encode n k (B k ((B k).symm (decode n k z))) = _
    rw [AddEquiv.apply_symm_apply,encode_decode]
  incidence k x := on_all B inc k x

end IndexGeometry.TOP05.JamesBonds.Charts.Relative

namespace IndexGeometry.TOP05.JamesColumnCohomology
open JamesBonds JamesSplittingSpec TriangleSpec JamesBonds.Charts.Relative

def Represented : Prop :=
  ∀ [Preadditive CatSp] (p : ℕ), p.Prime →
  ∀ (n : ℕ) (h : IsCGWH (power (p*(n+1)) 1))
    (G : Type) [AddCommGroup G] (hG : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB G)),
    Columns.UnitsAt p G →
    Nonempty ((L.obj (Sequential.suspensionSpectrumOf ⟨power (p*(n+1)) 1,h⟩) ⟶
      susp ((n+1)*(p*2-2)) (OrthogonalSpec.restrict (EMSpec.HSp hG))) ≃+
      reduced (power (p*(n+1)) 1) G (((n+1)*(p*2-2) : ℕ) : ℤ))

def Layers : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (n : ℕ) (G : Type) [AddCommGroup G], Columns.UnitsAt p G →
    Concentrated (p*(n+1)) G ∧ ∃ B : Basis (p*(n+1)) G, Incidences B

theorem comparisonOfLayers (rep : Represented) (layers : Layers) : Comparison := by
  intro a p hp n h G _ hG hg
  obtain ⟨e⟩ := rep p hp n h G hG hg
  obtain ⟨hc,B,hi⟩ := layers p hp n G hg
  exact ⟨e.trans (ordinaryCalculation hp (Nat.succ_pos n) G hc (coordinates hc B hi))⟩

theorem ofLayers (rep : Represented) (layers : Layers) : JamesColumnCohomologySpec.result :=
  ofComparison (comparisonOfLayers rep layers)

end IndexGeometry.TOP05.JamesColumnCohomology

namespace IndexGeometry.TOP05.JamesBonds.Charts.Shape
variable {n k : ℕ} {b : Shape n k}

namespace Cut
def blocks (b : Shape n k) (j : Fin k) := Finset.univ.filter fun i => b.col i = j

lemma blocks_card (b : Shape n k) (j : Fin k) : (blocks b j).card = b.size j :=
  (Fintype.card_subtype _).symm

def cutChoices (j : Fin k) (a : ℕ) (ha : a+1 < b.size j) :
    {c : Cut b // c.j = j ∧ c.L.card = a+1} ≃
      ↥((blocks b j).powersetCard (a+1)) := by
  let f : {c : Cut b // c.j = j ∧ c.L.card = a+1} →
      ↥((blocks b j).powersetCard (a+1)) := fun c =>
    ⟨c.val.L,Finset.mem_powersetCard.mpr ⟨fun i hi => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(c.val.within i hi).trans c.property.1⟩,c.property.2⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro c d h
    exact Subtype.ext (Cut.ext (c.property.1.trans d.property.1.symm) (congrArg Subtype.val h))
  · rintro ⟨L,hL⟩
    obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp hL
    have ne : L.Nonempty := Finset.card_pos.mp (by omega)
    have ns : ¬ blocks b j ⊆ L := by
      intro hs
      have le := Finset.card_le_card hs
      rw [blocks_card] at le
      omega
    obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp ns
    let c : Cut b := ⟨j,L,fun _ h => (Finset.mem_filter.mp (sub h)).2,ne,
      i,(Finset.mem_filter.mp hi).2,hn⟩
    exact ⟨⟨c,rfl,card⟩,rfl⟩

lemma number (j : Fin k) (a d : ℕ) (h : b.size j = (a+1)+(d+1)) :
    Nat.card {c : Cut b // c.j = j ∧ c.L.card = a+1} = Columns.shuffles a d := by
  rw [Nat.card_congr (cutChoices j a (by omega : a+1 < b.size j)),Nat.card_eq_fintype_card,
    Fintype.card_coe,Finset.card_powersetCard,blocks_card,h]
  rfl

end Cut
end IndexGeometry.TOP05.JamesBonds.Charts.Shape

namespace IndexGeometry.TOP05.JamesBonds
namespace Columns

def combineAt {k : ℕ} (v : Fin (k+1) → ℕ) (j i : Fin k) : ℕ :=
  if i < j then v i.castSucc else if j < i then v i.succ else merge (v i.castSucc) (v i.succ)

lemma combine_inj {k : ℕ} {v w : Fin (k+1) → ℕ} (j : Fin k)
    (h : combineAt v j = combineAt w j) (e : v j.castSucc = w j.castSucc) : v = w := by
  funext i
  rcases le_or_gt i j.castSucc with g|g
  · let l : Fin k := ⟨i.val,lt_of_le_of_lt (show i.val ≤ j.val from g) j.isLt⟩
    have hi : i = l.castSucc := rfl
    rcases g.eq_or_lt with t|t
    · rw [t,e]
    · have hl : l < j := t
      rw [hi]
      simpa [combineAt,hl] using congrFun h l
  · let l : Fin k := ⟨i.val-1,by omega⟩
    have hi : i = l.succ := by ext; simp [l]; omega
    rw [hi]
    have hj : j ≤ l := by have t : j.val < i.val := g; change j.val ≤ i.val-1; omega
    rcases hj.eq_or_lt with t|t
    · rw [← t]
      have d := congrFun h j
      simp only [combineAt,lt_self_iff_false,ite_false,merge] at d
      omega
    · simpa [combineAt,t,t.not_gt] using congrFun h l

end Columns
namespace Charts.Shape
open Columns
variable {n k : ℕ}

def letters (b : Shape n k) (i : Fin k) := b.size i - 1
def merged (d : Shape n (k+1)) (j : Fin k) := List.ofFn (combineAt d.letters j)

namespace Cut
variable {b : Shape n k} (c : Cut b)

lemma count_index (i : Fin (k+1)) :
    c.refined.size i = (Finset.univ.filter fun l => c.index l = i).card := by
  let e : {x // c.refined.col x = i} ≃ {x // c.index x = i} :=
    c.shuffle.subtypeEquiv (fun _ => Iff.rfl)
  exact (Fintype.card_congr e).trans (Fintype.card_subtype _)

lemma left_size : c.refined.size c.j.castSucc = c.L.card := by
  rw [count_index]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  unfold index
  have h := c.within i
  split_ifs <;> grind

lemma sizes : c.refined.size c.j.castSucc + c.refined.size c.j.succ = b.size c.j := by
  rw [left_size,count_index,← blocks_card]
  have e : (Finset.univ.filter fun i => c.index i = c.j.succ) = blocks b c.j \ c.L := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,blocks,Finset.mem_sdiff]
    unfold index
    have h := c.within i
    split_ifs <;> grind
  rw [e,add_comm,Finset.card_sdiff_add_card_eq_card]
  intro i h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,c.within i h⟩

lemma size_before (i : Fin k) (h : i < c.j) :
    c.refined.size i.castSucc = b.size i := by
  rw [count_index,← blocks_card]
  congr 1
  ext u
  simp only [blocks,Finset.mem_filter,Finset.mem_univ,true_and]
  unfold index
  have hu := c.within u
  split_ifs <;> grind

lemma size_after (i : Fin k) (h : c.j < i) :
    c.refined.size i.succ = b.size i := by
  rw [count_index,← blocks_card]
  congr 1
  ext u
  simp only [blocks,Finset.mem_filter,Finset.mem_univ,true_and]
  unfold index
  have hu := c.within u
  split_ifs <;> grind

lemma merged_refined : c.refined.merged c.j = b.word := by
  unfold merged word
  congr 1
  funext i
  rcases lt_trichotomy i c.j with h|h|h
  · simp [combineAt,h,letters,c.size_before i h]
  · subst i
    simp only [combineAt,lt_self_iff_false,ite_false,letters,merge]
    have := c.sizes
    have := c.refined.size_pos c.j.castSucc
    have := c.refined.size_pos c.j.succ
    omega
  · simp [combineAt,h,h.not_gt,letters,c.size_after i h]

lemma refine_iff (d : Shape n (k+1)) :
    c.refined = d ↔ d.merged c.j = b.word ∧ c.L.card = d.size c.j.castSucc := by
  constructor
  · rintro rfl
    exact ⟨c.merged_refined,c.left_size.symm⟩
  · rintro ⟨hm,hl⟩
    apply word_injective
    have e : combineAt c.refined.letters c.j = combineAt d.letters c.j := List.ofFn_injective (c.merged_refined.trans hm.symm)
    exact congrArg List.ofFn (combine_inj c.j e (by rw [c.left_size,hl]))

lemma multiplicity (d : Shape n (k+1)) (j : Fin k) :
    Nat.card {s : Cut b // s.j = j ∧ s.refined = d} =
      if d.merged j = b.word then shuffles (d.letters j.castSucc) (d.letters j.succ) else 0 := by
  split
  next h =>
    have e : {s : Cut b | s.j = j ∧ s.refined = d} =
        {s | s.j = j ∧ s.L.card = d.size j.castSucc} := by
      ext s
      simp only [Set.mem_ofPred_eq,s.refine_iff]
      by_cases hs : s.j = j <;> simp [hs,h]
    have he : combineAt d.letters j = b.letters := List.ofFn_injective h
    have hs := congrFun he j
    simp only [combineAt,lt_self_iff_false,ite_false,merge,letters] at hs
    have := d.size_pos j.castSucc
    have := d.size_pos j.succ
    have := b.size_pos j
    change Nat.card ↥{s : Cut b | s.j = j ∧ s.refined = d} = _
    rw [e]
    have eq : d.size j.castSucc = d.letters j.castSucc + 1 := by unfold letters; omega
    rw [eq]
    exact number _ _ _ (by unfold letters; omega)
  next h =>
    let : IsEmpty {s : Cut b // s.j = j ∧ s.refined = d} :=
      ⟨fun s => h (by obtain ⟨s,rfl,rfl⟩ := s; exact s.merged_refined)⟩
    exact Nat.card_of_isEmpty

end Cut
end Charts.Shape
end IndexGeometry.TOP05.JamesBonds

namespace IndexGeometry.TOP05.JamesBonds.Columns
variable {G : Type*} [AddCommGroup G]

lemma combine_zero {k : ℕ} (v : Fin (k+2) → ℕ) :
    List.ofFn (combineAt v 0) =
      merge (v 0) (v (Fin.succ 0)) :: List.ofFn (fun i : Fin k => v i.succ.succ) := by
  rw [List.ofFn_succ]
  simp [combineAt]

lemma combine_succ {k : ℕ} (v : Fin (k+2) → ℕ) (j : Fin k) :
    List.ofFn (combineAt v j.succ) =
      v 0 :: List.ofFn (combineAt (fun i => v i.succ) j) := by
  rw [List.ofFn_succ]
  simp [combineAt]
  rfl

lemma boundary_sum {k : ℕ} (f : List ℕ → G) (v : Fin (k+1) → ℕ) :
    boundary f (List.ofFn v) = ∑ j : Fin k, ((-1 : ℤ)^j.val) •
      (shuffles (v j.castSucc) (v j.succ) • f (List.ofFn (combineAt v j))) := by
  induction k generalizing f with
  | zero => simp [List.ofFn_succ,boundary]
  | succ k ih =>
    rw [Fin.sum_univ_succ,combine_zero,List.ofFn_succ]
    let u : Fin (k+1) → ℕ := fun i => v i.succ
    have e : boundary f (v 0 :: List.ofFn u) =
        shuffles (v 0) (u 0) • f (merge (v 0) (u 0) :: List.ofFn (fun i => u i.succ)) -
        boundary (fun t => f (v 0::t)) (List.ofFn u) := by
      rw [List.ofFn_succ,bd]
    rw [e,ih _ u]
    simp only [Fin.val_zero,pow_zero,one_smul,Fin.castSucc_zero,combine_succ,
      Fin.val_succ,pow_succ,mul_neg_one,neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg]
    rfl

end IndexGeometry.TOP05.JamesBonds.Columns

namespace IndexGeometry.TOP05.JamesBonds.Charts.Relative
open Columns Finsupp
variable {n k : ℕ} {G : Type} [AddCommGroup G]

/-- The matrix entry of the algebraic differential is the alternating count
of the actual normal rays indexed by the two shapes. -/
lemma entry (b : Shape n k) (d : Shape n (k+1)) (x : G) :
    diff (single d.word x) b.word = ∑ j : Fin k, ((-1 : ℤ)^j.val) •
      (Nat.card {s : b.Cut // s.j = j ∧ s.refined = d} • x) := by
  let ev : (G →+ Columns.Chains G) →+ G :=
    { toFun := fun f => f x b.word
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  rw [diff,liftAddHom_apply_single]
  change ev (Columns.boundary singleAddHom (List.ofFn d.letters)) = _
  rw [boundary_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul,map_nsmul,Shape.Cut.multiplicity]
  change _ • (_ • single (d.merged j) x b.word) = _
  rw [single_apply]
  split <;> simp

def LocalIncidence (B : Basis n G) : Prop :=
  ∀ k (b : Shape n k) (d : Shape n (k+1)) (x : G),
    B k (incidenceMap n k G ((B (k+1)).symm (single d x))) b =
      ∑ j : Fin k, ((-1 : ℤ)^j.val) •
        (Nat.card {s : b.Cut // s.j = j ∧ s.refined = d} • x)

lemma incidences_of_local {B : Basis n G} (h : LocalIncidence B) : Incidences B := by
  intro k d x
  have eq : B k (incidenceMap n k G ((B (k+1)).symm (single d x))) =
      decode n k (diff (single d.word x)) := by
    ext b
    rw [h k b d x,← entry]
    rfl
  rw [eq,encode_decode,component_diff,component_single,ite_eq_left
    ⟨by simp [Shape.word],d.word_weight⟩]

end IndexGeometry.TOP05.JamesBonds.Charts.Relative

namespace IndexGeometry.TOP05.JamesColumnCohomology.Stable
open JamesSplittingSpec TriangleSpec JamesBonds.Charts.Relative
open JointGeometry.EM.SpectrumProducts JointGeometry.StableExact.Biproducts
open JointGeometry.StableModels.Specs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (G : Type) [AddCommGroup G]

/-- Keep the pointwise sum and the classification at all levels together,
so shifting does not require transporting maps through equalities of spaces. -/
structure Model (E : Spc) (d : ℕ) where
  omega : Sequential.isOmegaSpectrum E
  plus : spectrumProd E E ⟶ E
  left : ∀ i x, plus.hom.level i ((E.obj.stage i).point,x) = x
  right : ∀ i x, plus.hom.level i (x,(E.obj.stage i).point) = x
  classify : ∀ i (X : BasedSpace.{0}), Nonempty (Spaces.basedCells X) →
    ∃ e : Spaces.Classes X (E.obj.stage i) ≃ reduced X G (((d+i : ℕ)) : ℤ),
      (∀ f g j : BasedMap X (E.obj.stage i),
        (∀ x, j x = plus.hom.level i (f x,g x)) →
        e (CofiberSpec.cls j) = e (CofiberSpec.cls f) + e (CofiberSpec.cls g)) ∧
      ∀ (a : BasedMap X X) (f : BasedMap X (E.obj.stage i)),
        e (CofiberSpec.cls (f.comp a)) = EMRepresentSpec.pullH a G (d+i) (e (CofiberSpec.cls f))

def addLevel (i : ℕ) :
    BasedMap (spaceProd (Linearize.L G i) (Linearize.L G i)) (Linearize.L G i) := by
  let X := Linearize.L G i
  let T := spaceProd X X
  have c : UCompactlyGeneratedSpace.{0} T :=
    (spaceProd_isCGWH (Linearize.convenient G i) (Linearize.convenient G i)).1
  refine ⟨⟨fun p => Linearize.addAt G i p.1 p.2,?_⟩,zero_add (0 : Linearize.Vals G i)⟩
  apply continuous_from_uCompactlyGeneratedSpace
  intro K f
  let u := (spaceFst X X).hom.comp f
  let v := (spaceSnd X X).hom.comp f
  let : LocallyCompactSpace K := (show ∀ A : Type, ∀ [TopologicalSpace A] [CompactSpace A] [T2Space A], LocallyCompactSpace A from fun A _ _ _ => inferInstance) K
  exact (Linearize.addFamily_cont G i u u.continuous).comp
    (continuous_id.prodMk v.continuous)

abbrev R := OrthogonalSpec.restrict (EMSpec.HSp (Linearize.spectrum G))

def plusMap : spectrumProd (R G) (R G) ⟶ R G :=
  ⟨⟨addLevel G,fun i t x =>
    (map_add (LinearizeSpec.push G (Linearize.base i) (Linearize.base (i+1))
      (Linearize.move (OrthogonalSpec.circle i t))) (show Linearize.Vals G i from x.1) (show Linearize.Vals G i from x.2)).symm⟩⟩

def initial : Model G (R G) 0 where
  omega := (Linearize.stable G (Linearize.spectrum G)).1
  plus := plusMap G
  left i x := zero_add (show Linearize.Vals G i from x)
  right i x := add_zero (show Linearize.Vals G i from x)
  classify i X h := by
    rw [Nat.zero_add]
    obtain ⟨ι,_,hr,_⟩ := EMRepresent.classification.{0}
    obtain ⟨e,he,ha,hn⟩ := hr G i X h
    refine ⟨e,?_,fun a f => (he _).trans (hn X a f)⟩
    intro f g j hj
    exact (he j).trans ((ha f g j hj).trans (congrArg₂ (· + ·) (he f).symm (he g).symm))

variable {G} {E : Spc} {d : ℕ}

def Model.next (m : Model G E d) : Model G (convenientShift 1 E) (d+1) where
  omega i := m.omega (i+1)
  plus := ⟨⟨fun i => m.plus.hom.level (i+1),fun i => m.plus.hom.commute (i+1)⟩⟩
  left i := m.left (i+1)
  right i := m.right (i+1)
  classify i X h := by
    rw [show d+1+i = d+(i+1) by omega]
    exact m.classify (i+1) X h

def shifted (G : Type) [AddCommGroup G] (d : ℕ) :
    Model G (convenientShift (d : ℤ) (R G)) d := by
  induction d with
  | zero => exact initial G
  | succ d ih =>
    have e : convenientShift ((d+1 : ℕ) : ℤ) (R G) =
        convenientShift 1 (convenientShift (d : ℤ) (R G)) := by
      apply (show ∀ {A B : Spc}, A.obj = B.obj → A = B from by rintro ⟨a,ha⟩ ⟨b,hb⟩ e; change a = b at e; subst b; rfl)
      exact Function.iterate_succ_apply' forwardShift d (R G).obj
    rw [e]
    exact ih.next

variable [Preadditive CatSp]

lemma localized_sum (m : Model G E d) {W : Spc} (f g : W ⟶ E) :
    L.map (spectrumPair f g ≫ m.plus) = L.map f + L.map g := by
  let z := constantConvenientMap W E
  have hz : L.map z = 0 := localizationMap_constant W E
  have pair : L.map (spectrumPair f g) =
      L.map (spectrumPair f z) + L.map (spectrumPair z g) := by
    apply BinaryFan.IsLimit.hom_ext (localizedSpectrumProdIsProduct E E)
    · change _ ≫ L.map (spectrumFst E E) = _ ≫ L.map (spectrumFst E E)
      rw [Preadditive.add_comp,← L.map_comp,← L.map_comp,← L.map_comp]
      change L.map f = L.map f + L.map z
      rw [hz,add_zero]
    · change _ ≫ L.map (spectrumSnd E E) = _ ≫ L.map (spectrumSnd E E)
      rw [Preadditive.add_comp,← L.map_comp,← L.map_comp,← L.map_comp]
      change L.map g = L.map z + L.map g
      rw [hz,zero_add]
  have hf : spectrumPair f z ≫ m.plus = f :=
    ObjectProperty.hom_ext _ (SpectrumMap.ext fun i x => m.right i (f.hom.level i x))
  have hg : spectrumPair z g ≫ m.plus = g :=
    ObjectProperty.hom_ext _ (SpectrumMap.ext fun i x => m.left i (g.hom.level i x))
  rw [L.map_comp,pair,Preadditive.add_comp,← L.map_comp,← L.map_comp,hf,hg]


abbrev W {X : BasedSpace.{0}} (h : IsCGWH X) := Sequential.suspensionSpectrumOf ⟨X,h⟩

def extend {X : BasedSpace.{0}} (h : IsCGWH X) (f : BasedMap X (E.obj.stage 0)) :
    W h ⟶ E := ⟨suspensionSpectrumExtension f⟩

def pointSum (m : Model G E d) {X : BasedSpace.{0}} (h : IsCGWH X)
    (f g : BasedMap X (E.obj.stage 0)) : BasedMap X (E.obj.stage 0) :=
  (m.plus.hom.level 0).comp (spacePair h.1 f g)

lemma extend_sum (m : Model G E d) {X : BasedSpace.{0}} (h : IsCGWH X)
    (f g : BasedMap X (E.obj.stage 0)) :
    L.map (extend h (pointSum m h f g)) = L.map (extend h f) + L.map (extend h g) := by
  rw [← localized_sum m]
  apply congrArg (fun a : W h ⟶ E => L.map a)
  apply ObjectProperty.hom_ext _
  exact Triangles.free_ext (fun x => rfl)

variable {X Y Z : BasedSpace.{0}}

abbrev free (h : IsCGWH X) (k : IsCGWH Y) (a : BasedMap X Y) :=
  freeMap (X := ⟨X,h⟩) (Y := ⟨Y,k⟩) a

omit [Preadditive CatSp] in
lemma free_comp (h : IsCGWH X) (k : IsCGWH Y) (l : IsCGWH Z)
    (a : BasedMap X Y) (b : BasedMap Y Z) :
    free h k a ≫ free k l b = free h l (b.comp a) :=
  ObjectProperty.hom_ext _ (Triangles.free_ext (fun _ => rfl))

open EMRepresentSpec

theorem onCW (m : Model G E d) {X : BasedSpace.{0}} (h : IsCGWH X)
    (cx : Nonempty (Spaces.basedCells X)) :
    ∃ e : (L.obj (W h) ⟶ L.obj E) ≃+ reduced X G d,
      ∀ (a : BasedMap X X) (y : L.obj (W h) ⟶ L.obj E),
        e (L.map (free h h a) ≫ y) = pullH a G d (e y) := by
  obtain ⟨_,adj⟩ := Triangles.adjunction X cx.some
  obtain ⟨a,ha⟩ := adj E m.omega
  obtain ⟨b,hb,hn⟩ := m.classify 0 X cx
  let e : (L.obj (W h) ⟶ L.obj E) ≃ reduced X G d := a.symm.trans b
  have he (f : BasedMap X (E.obj.stage 0)) :
      e (L.map (extend h f)) = b (CofiberSpec.cls f) := by
    change b (a.symm (L.map (extend h f))) = _
    exact congrArg b ((congrArg a.symm (ha f).symm).trans (a.symm_apply_apply _))
  have sur : Function.Surjective (fun f : BasedMap X (E.obj.stage 0) => L.map (extend h f)) := by
    intro z
    obtain ⟨y,rfl⟩ := a.surjective z
    obtain ⟨f,rfl⟩ := Quotient.exists_rep y
    exact ⟨f,(ha f).symm⟩
  have add : ∀ x y, e (x+y) = e x + e y := by
    intro x y
    obtain ⟨f,rfl⟩ := sur x
    obtain ⟨g,rfl⟩ := sur y
    change e (L.map (extend h f) + L.map (extend h g)) = _
    rw [← extend_sum m,he,he,he]
    exact hb f g _ (fun _ => rfl)
  refine ⟨{e with map_add' := add},?_⟩
  intro u y
  obtain ⟨f,rfl⟩ := sur y
  change e (L.map (free h h u) ≫ L.map (extend h f)) = pullH u G d (e (L.map (extend h f)))
  have eq : free h h u ≫ extend h f = extend h (f.comp u) :=
    ObjectProperty.hom_ext _ (Triangles.free_ext (fun _ => rfl))
  rw [← L.map_comp,eq,he,he]
  exact hn u f

open JointGeometry.StableModels OrdinarySpec HomologicalComplex

omit [Preadditive CatSp] in
lemma stable_retract (h : IsCGWH X) (k : IsCGWH Y) (s : BasedMap X Y) (r : BasedMap Y X)
    (hr : (r.comp s).hom.HomotopicRel (BasedMap.id X).hom {X.point}) :
    L.map (free h k s) ≫ L.map (free k h r) = 𝟙 (L.obj (W h)) := by
  rw [← L.map_comp,free_comp]
  have eq : free h h (.id X) = 𝟙 (W h) :=
    ObjectProperty.hom_ext _ (Triangles.free_ext (fun _ => rfl))
  rw [← L.map_id,← eq]
  exact localized_maps_eq_of_homotopy
    (suspensionSpectrumExtensionHomotopy (E := suspensionSpectrum X) hr.some)

omit [Preadditive CatSp] in
lemma ordinary_retract (s : BasedMap X Y) (r : BasedMap Y X)
    (hr : (r.comp s).hom.HomotopicRel (BasedMap.id X).hom {X.point}) (x : H X G d) :
    pullH s G d (pullH r G d x) = x := by
  rw [← EMNormalization.pull_comp]
  have hh : P202Specs.PrismHomotopy.PairHomotopy (SmashSpec.pointed (r.comp s))
      (SmashSpec.pointed (.id X)) :=
    ⟨hr.some.toHomotopy, by
      rintro t ⟨a,ha⟩
      exact (hr.some.eq_fst t ha).trans ((congrArg (r.comp s) ha).trans (r.comp s).point_eq)⟩
  refine (congrArg (fun k => k x) ((Ordinary.homotopy G).2 hh (d : ℤ)).2).trans ?_
  change homologyMap ((contra G).map (push (.id X)).op) (d : ℤ) x = x
  rw [push_identity,op_id,(contra G).map_id,homologyMap_id]
  rfl

theorem dominated (m : Model G E d) (h : IsCGWH X) (cy : Nonempty (Spaces.basedCells Y))
    (s : BasedMap X Y) (r : BasedMap Y X) (hr : (r.comp s).hom.HomotopicRel (BasedMap.id X).hom {X.point}) :
    Nonempty ((L.obj (W h) ⟶ L.obj E) ≃+ reduced X G d) := by
  obtain ⟨k,_⟩ := Triangles.adjunction Y cy.some
  obtain ⟨e,he⟩ := onCW m k cy
  let u := L.map (free h k s)
  let v := L.map (free k h r)
  have uv : u ≫ v = 𝟙 _ := stable_retract h k s r hr
  have nat (y : L.obj (W k) ⟶ L.obj E) :
      e (v ≫ u ≫ y) = pullH r G d (pullH s G d (e y)) := by
    unfold u v
    rw [← Category.assoc,← L.map_comp,free_comp,he,EMNormalization.pull_comp]
  refine ⟨{ toFun := fun x => pullH s G d (e (v ≫ x))
            invFun := fun z => u ≫ e.symm (pullH r G d z)
            left_inv := ?_
            right_inv := ?_
            map_add' := ?_ }⟩
  · intro x
    dsimp only
    rw [← nat,e.symm_apply_apply,← Category.assoc,uv,Category.id_comp,
      ← Category.assoc,uv,Category.id_comp]
  · intro z
    dsimp only
    rw [nat,e.apply_symm_apply,ordinary_retract s r hr,ordinary_retract s r hr]
  · intro x y
    rw [Preadditive.comp_add,map_add,map_add]

def DominatedPowers : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ n : ℕ,
    let X := power (p*(n+1)) 1
    ∃ Y : BasedSpace.{0}, Nonempty (Spaces.basedCells Y) ∧
      ∃ (s : BasedMap X Y) (r : BasedMap Y X), (r.comp s).hom.HomotopicRel (BasedMap.id X).hom {X.point}

omit [Preadditive CatSp] in
theorem represented (hc : DominatedPowers) : Represented := by
  intro a p hp n h G _ hG _
  obtain ⟨Y,cy,s,r,hr⟩ := hc p hp n
  exact dominated (shifted G ((n+1)*(p*2-2))) h cy s r hr

end IndexGeometry.TOP05.JamesColumnCohomology.Stable

namespace IndexGeometry.TOP05.JamesColumnCohomology.Stable
open JamesSplittingSpec JamesBonds.Product JamesBonds.Charts Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {n r : ℕ} {Y : BasedSpace.{0}}

/-- Data on representatives that descend through the permutation and fat wedge relations. -/
structure Descent (n r : ℕ) (Y : BasedSpace.{0}) where
  val : C(Block n r, Y)
  perm : ∀ σ u, val u = val (act σ u)
  fat : ∀ u i, u.2 i = (Spaces.sphere r).point → val u = Y.point

def Descent.desc (a : Descent n r Y) : BasedMap (power n r) Y := by
  let f : Input n r → Y := Sum.elim a.val (fun _ => Y.point)
  have hf : Continuous f := continuous_sum_dom.mpr ⟨a.val.continuous,continuous_const⟩
  have eq : ∀ u v, Identify n (Spaces.sphere r) u v → f u = f v := by
    intro u v h
    cases h with
    | perm z x σ => exact a.perm σ (z,x)
    | collapse z x i h => exact a.fat (z,x) i h
  have q : IsQuotientMap (project n r) := isQuotientMap_quot_mk
  exact ⟨⟨Quot.lift f eq,q.continuous_iff.mpr hf⟩,rfl⟩

lemma descendHomotopy (a b : BasedMap (power n r) Y)
    (H : unitInterval → Descent n r Y)
    (hc : Continuous (fun z : unitInterval × Block n r => (H z.1).val z.2))
    (h₀ : ∀ u : Block n r, (H 0).val u = a (label u))
    (h₁ : ∀ u : Block n r, (H 1).val u = b (label u)) :
    a.hom.HomotopicRel b.hom {(power n r).point} := by
  let F : unitInterval × Out n r → Y := fun z => (H z.1).desc z.2
  have cf : Continuous F := by
    have q : IsQuotientMap (project n r) := isQuotientMap_quot_mk
    apply q.continuous_lift_prod_right
    apply (Homeomorph.prodSumDistrib (X := unitInterval) (Y := Block n r)
      (Z := Unit)).symm.isQuotientMap.continuous_iff.mpr
    exact continuous_sum_dom.mpr ⟨hc,continuous_const⟩
  refine ⟨{ toFun := F, continuous_toFun := cf, map_zero_left := ?_,
            map_one_left := ?_, prop' := ?_ }⟩
  · intro x
    induction x using Quot.ind with
    | _ z => cases z with
      | inl u => exact h₀ u
      | inr _ => exact a.point_eq.symm
  · intro x
    induction x using Quot.ind with
    | _ z => cases z with
      | inl u => exact h₁ u
      | inr _ => exact b.point_eq.symm
  · rintro t x (hx : x = _)
    subst x
    exact a.point_eq.symm

open KTheoryFoundations.TopologyModelSpec (vertex)
abbrev resolution (X : BasedSpace.{0}) :=
  based (SSet.toTop.obj (TopCat.toSSet.obj X.space)) (vertex (TopCat.toSSetObj₀Equiv.symm X.point))

/-- It suffices to lift the projection to singular realization up to an
equivariant deformation on the uncollapsed labelled configuration space. -/
structure Lift (n r : ℕ) where
  sectionMap : Descent n r (resolution (power n r))
  deform : C(unitInterval × Block n r, Block n r)
  perm : ∀ t σ u, deform (t,act σ u) = act σ (deform (t,u))
  fat : ∀ t u i, u.2 i = (Spaces.sphere r).point →
    (deform (t,u)).2 i = (Spaces.sphere r).point
  start : ∀ u, label (deform (0,u)) =
    sSetTopAdj.counit.app (power n r).space (sectionMap.val u)
  finish : ∀ u, deform (1,u) = u

theorem dominance (hl : ∀ n : ℕ, 2 ≤ n → Nonempty (Lift n 1)) : DominatedPowers := by
  intro p hp m
  let n := p*(m+1)
  have hn : 2 ≤ n := hp.two_le.trans (Nat.le_mul_of_pos_right p (Nat.succ_pos _))
  obtain ⟨a⟩ := hl n hn
  obtain ⟨_,cy,f,hf,_⟩ := Cellular.basedApproximation (power n 1)
  refine ⟨resolution (power n 1),cy,a.sectionMap.desc,f,?_⟩
  have cl : Continuous (label (n := n) (r := 1)) := continuous_quot_mk.comp continuous_inl
  let H : unitInterval → Descent n 1 (power n 1) := fun t =>
    { val := ⟨fun u => label (a.deform (t,u)),
        cl.comp (a.deform.continuous.comp (continuous_const.prodMk continuous_id))⟩
      perm := by
        intro σ u
        change label _ = label (a.deform (t,act σ u))
        rw [a.perm,label_act σ (a.deform (t,u))]
      fat := fun u i hi => Quot.sound (Identify.collapse _ _ i (a.fat t u i hi)) }
  apply descendHomotopy _ _ H (cl.comp a.deform.continuous)
  · intro u
    change label (a.deform (0,u)) = f.hom (a.sectionMap.val u)
    rw [hf]
    exact a.start u
  · intro u
    exact congrArg label (a.finish u)

end IndexGeometry.TOP05.JamesColumnCohomology.Stable

namespace IndexGeometry.TOP05.JamesColumnCohomology.Flags
open JamesSplittingSpec JamesBonds.Product JamesBonds.Charts
set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Weight of a set of strict inequalities. It is positive precisely
when all chosen tests are positive and exceed all omitted tests. -/
def gap (s : Finset I) (q : I → ℝ) (ij : Option I × Option I) : ℝ :=
  match ij with
  | (some i, some j) => if i ∈ s ∧ j ∉ s then q i - q j else 1
  | (some i, none) => if i ∈ s then q i else 1
  | (none, _) => 1

def weight (s : Finset I) (q : I → ℝ) : ℝ :=
  max 0 (Finset.univ.inf' Finset.univ_nonempty (gap s q))

lemma continuous_weight (s : Finset I) : Continuous (weight s) := by
  unfold weight
  apply Continuous.max continuous_const
  apply Continuous.finset_inf'_apply
  rintro ⟨_|i,_|j⟩ _
  all_goals simp only [gap]
  all_goals (try split_ifs) <;> fun_prop

lemma positive (s : Finset I) (q : I → ℝ) :
    0 < weight s q ↔ ∀ i ∈ s, 0 < q i ∧ ∀ j ∉ s, q j < q i := by
  simp only [weight,lt_max_iff,lt_self_iff_false,false_or,Finset.lt_inf'_iff,
    Finset.mem_univ,forall_true_left]
  constructor
  · intro h i hi
    constructor
    · simpa [gap,hi] using h (some i,none)
    · intro j hj
      simpa [gap,hi,hj,sub_pos] using h (some i,some j)
  · rintro h ⟨_|i,_|j⟩
    all_goals simp only [gap]
    all_goals (try split_ifs with h') <;> first
      | exact one_pos
      | exact (h i h').1
      | exact sub_pos.mpr ((h i h'.1).2 j h'.2)

lemma nested {s t : Finset I} {q : I → ℝ}
    (hs : 0 < weight s q) (ht : 0 < weight t q) : s ⊆ t ∨ t ⊆ s := by
  by_contra! h
  obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp h.1
  obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp h.2
  exact lt_asymm (((positive s q).mp hs i hi).2 j hj')
    (((positive t q).mp ht j hj).2 i hi')

def support (q : I → ℝ) := Finset.univ.filter fun i => 0 < q i

lemma full (q : I → ℝ) : 0 < weight (support q) q := by
  rw [positive]
  simp only [support,Finset.mem_filter,Finset.mem_univ,true_and,not_lt]
  exact fun i hi => ⟨hi,fun j hj => lt_of_le_of_lt hj hi⟩

lemma weight_perm (e : Equiv.Perm I) (s : Finset I) (q : I → ℝ) :
    weight (s.map e.toEmbedding) (q ∘ e.symm) = weight s q := by
  let p := Equiv.prodCongr (Equiv.optionCongr e) (Equiv.optionCongr e)
  have eq (ij : Option I × Option I) :
      gap (s.map e.toEmbedding) (q ∘ e.symm) (p ij) = gap s q ij := by
    rcases ij with ⟨_|i,_|j⟩ <;> simp [p,gap]
  unfold weight
  congr 1
  apply le_antisymm
  · apply Finset.le_inf'
    intro i _
    exact (Finset.inf'_le _ (Finset.mem_univ (p i))).trans_eq (eq i)
  · apply Finset.le_inf'
    intro j _
    obtain ⟨i,rfl⟩ := p.surjective j
    rw [eq]
    exact Finset.inf'_le _ (Finset.mem_univ i)


abbrev Test (n : ℕ) := (Fin n × Fin n × Bool) ⊕ (Fin n × Fin 2 × Bool)
variable {n : ℕ}

def score (u : Block n 1) : Test n → ℝ
  | .inl (i,j,true) => (u.1.val i).1 - (u.1.val j).1
  | .inl (i,j,false) => (u.1.val i).2 - (u.1.val j).2
  | .inr (i,k,true) => (u.2 i).val k
  | .inr (i,k,false) => -((u.2 i).val k)

lemma continuous_score : Continuous (score (n := n)) := by
  have h (i : Fin n) (k : Fin 2) :
      Continuous (fun u : Block n 1 => (u.2 i).val k) :=
    (PiLp.continuous_apply 2 _ k).comp (continuous_subtype_val.comp
      ((continuous_apply i).comp continuous_snd))
  have p (i : Fin n) : Continuous (fun u : Block n 1 => u.1.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  apply continuous_pi
  rintro (⟨i,j,_|_⟩|⟨i,k,_|_⟩) <;> simp only [score]
  · exact (p i).snd.sub (p j).snd
  · exact (p i).fst.sub (p j).fst
  · exact (h i k).neg
  · exact h i k

def good (s : Finset (Test n)) : Prop :=
  (∀ i j : Fin n, i ≠ j → ∃ b : Bool, Sum.inl (i,j,b) ∈ s ∨ Sum.inl (j,i,b) ∈ s) ∧
  (∀ i : Fin n, ∃ k b, Sum.inr (i,k,b) ∈ s)

lemma support_good (u : Block n 1) : good (support (score u)) := by
  simp only [good,support,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro i j hij
    by_contra! h
    apply hij
    apply u.1.property
    apply Prod.ext
    · simpa only [score,sub_nonpos] using le_antisymm (sub_nonpos.mp (h true).1)
        (sub_nonpos.mp (h true).2)
    · exact le_antisymm (sub_nonpos.mp (h false).1) (sub_nonpos.mp (h false).2)
  · intro i
    by_contra! h
    have eq : (u.2 i).val = 0 := by
      ext k
      exact le_antisymm (h k true) (neg_nonpos.mp (h k false))
    have hx : (u.2 i).val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := (u.2 i).property
    simp [eq] at hx

def rename (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Test n) :=
  Equiv.sumCongr (Equiv.prodCongr σ (Equiv.prodCongr σ (Equiv.refl _)))
    (Equiv.prodCongr σ (Equiv.refl _))

lemma score_act (σ : Equiv.Perm (Fin n)) (u : Block n 1) :
    score (act σ u) = score u ∘ rename σ := by
  funext t
  rcases t with (⟨i,j,_|_⟩|⟨i,k,_|_⟩) <;> rfl

lemma good_map (σ : Equiv.Perm (Fin n)) {s : Finset (Test n)} (hs : good s) :
    good (s.map (rename σ).toEmbedding) := by
  constructor
  · intro i j hij
    obtain ⟨i,rfl⟩ := σ.surjective i
    obtain ⟨j,rfl⟩ := σ.surjective j
    obtain ⟨b,hb⟩ := hs.1 i j (fun eq => hij (congrArg σ eq))
    refine ⟨b,?_⟩
    exact hb.imp (fun h => Finset.mem_map.mpr ⟨_,h,rfl⟩) (fun h => Finset.mem_map.mpr ⟨_,h,rfl⟩)
  · intro i
    obtain ⟨i,rfl⟩ := σ.surjective i
    obtain ⟨k,b,hb⟩ := hs.2 i
    exact ⟨k,b,Finset.mem_map.mpr ⟨_,hb,rfl⟩⟩

open scoped Classical in
def total (u : Block n 1) :=
  ∑ s ∈ Finset.univ.filter (good (n := n)), weight s (score u)

lemma total_pos (u : Block n 1) : 0 < total u := by
  classical
  exact Finset.sum_pos' (fun _ _ => le_max_left _ _)
    ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _, support_good u⟩,full (score u)⟩

lemma continuous_total : Continuous (total (n := n)) :=
  continuous_finsetSum _ fun s _ => (continuous_weight s).comp continuous_score


open scoped Classical
abbrev Face (n : ℕ) := Finset (Test n)
def flagsAt (u : Block n 1) : Finset (Face n) :=
  Finset.univ.filter fun s => good s ∧ 0 < weight s (score u)

lemma mem_flags {s : Face n} {u : Block n 1} :
    s ∈ flagsAt u ↔ good s ∧ 0 < weight s (score u) := by simp [flagsAt]

lemma last_mem (u : Block n 1) : support (score u) ∈ flagsAt u :=
  mem_flags.mpr ⟨support_good u,full _⟩

lemma flag_le {s : Face n} {u : Block n 1} (hs : s ∈ flagsAt u) :
    s ⊆ support (score u) := fun i hi =>
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,((positive _ _).mp (mem_flags.mp hs).2 i hi).1⟩

lemma flag_order {s t : Face n} {u : Block n 1} (hs : s ∈ flagsAt u)
    (ht : t ∈ flagsAt u) : s ⊆ t ↔ s.card ≤ t.card := by
  refine ⟨Finset.card_le_card, fun h => ?_⟩
  rcases nested (mem_flags.mp hs).2 (mem_flags.mp ht).2 with h'|h'
  · exact h'
  · exact (Finset.eq_of_subset_of_card_le h' h).symm.subset

lemma closed_patch (F : Finset (Face n)) :
    IsClosed {u : Block n 1 | flagsAt u ⊆ F} := by
  have eq : {u : Block n 1 | flagsAt u ⊆ F} =
      ⋂ s : Face n, ⋂ (_ : good s), ⋂ (_ : s ∉ F),
        {u : Block n 1 | weight s (score u) ≤ 0} := by
    ext u
    simp only [Set.mem_ofPred_eq,Set.mem_iInter]
    constructor
    · exact fun h s hs hn => le_of_not_gt fun hw => hn (h (mem_flags.mpr ⟨hs,hw⟩))
    · intro h s hs
      obtain ⟨hg,hw⟩ := mem_flags.mp hs
      exact by_contra fun hn => hw.not_ge (h s hg hn)
  rw [eq]
  exact isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le ((continuous_weight s).comp continuous_score) continuous_const

def coord (u : Block n 1) (s : Face n) := weight s (score u) / total u

lemma continuous_coord (s : Face n) : Continuous fun u => coord u s :=
  ((continuous_weight s).comp continuous_score).div continuous_total (fun u => (total_pos u).ne')

lemma coord_nonneg (u : Block n 1) (s : Face n) : 0 ≤ coord u s :=
  div_nonneg (le_max_left _ _) (total_pos u).le

lemma sum_coord (u v : Block n 1) (h : flagsAt u ⊆ flagsAt v) :
    ∑ s ∈ flagsAt v, coord u s = 1 := by
  unfold coord
  rw [← Finset.sum_div]
  suffices ∑ s ∈ flagsAt v, weight s (score u) = total u by
    rw [this,div_self (total_pos u).ne']
  apply Finset.sum_subset
  · intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_flags.mp hs).1⟩
  · intro s hs hn
    exact le_antisymm (le_of_not_gt fun hp =>
      hn (h (mem_flags.mpr ⟨(Finset.mem_filter.mp hs).2,hp⟩))) (le_max_left _ _)

lemma total_act (σ : Equiv.Perm (Fin n)) (u : Block n 1) :
    total (act σ u) = total u := by
  symm
  apply Finset.sum_bij (fun s _ => s.map (rename σ.symm).toEmbedding)
  · intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,good_map _ (Finset.mem_filter.mp hs).2⟩
  · intro s hs t ht e
    exact Finset.map_injective _ e
  · intro t ht
    refine ⟨t.map (rename σ).toEmbedding,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,good_map _ (Finset.mem_filter.mp ht).2⟩,?_⟩
    rw [Finset.map_map]
    have e : (rename σ).toEmbedding.trans (rename σ.symm).toEmbedding =
        Function.Embedding.refl (Test n) := by
      ext x
      exact (rename σ).symm_apply_apply x
    rw [e,Finset.map_refl]
  · intro s _
    rw [score_act]
    exact (weight_perm (rename σ.symm) s (score u)).symm

lemma coord_act (σ : Equiv.Perm (Fin n)) (u : Block n 1) (s : Face n) :
    coord (act σ u) (s.map (rename σ.symm).toEmbedding) = coord u s := by
  unfold coord
  rw [total_act,score_act]
  exact congrArg (· / total u) (weight_perm (rename σ.symm) s (score u))


lemma flag_act (σ : Equiv.Perm (Fin n)) {u : Block n 1} {s : Face n}
    (hs : s ∈ flagsAt u) :
    s.map (rename σ.symm).toEmbedding ∈ flagsAt (act σ u) := by
  obtain ⟨hg,hp⟩ := mem_flags.mp hs
  refine mem_flags.mpr ⟨good_map _ hg,?_⟩
  rw [score_act]
  exact hp.trans_eq (weight_perm (rename σ.symm) s (score u)).symm

def axis (z : ℝ × ℝ) (b : Bool) := if b then z.1 else z.2

def respects (s : Face n) (b : Bool) (x : Fin n → ℝ) :=
  ∀ i j, Sum.inl (i,j,b) ∈ s → x j < x i

def lower (s : Face n) (b : Bool) (i : Fin n) :=
  Finset.univ.filter fun j => ∀ x, respects s b x → x j ≤ x i

lemma mem_lower {s : Face n} {b : Bool} {i j : Fin n} :
    j ∈ lower s b i ↔ ∀ x, respects s b x → x j ≤ x i := by simp [lower]

lemma rank_lt {s : Face n} {b : Bool} {i j : Fin n} (h : Sum.inl (i,j,b) ∈ s)
    {x : Fin n → ℝ} (hx : respects s b x) : (lower s b j).card < (lower s b i).card := by
  apply Finset.card_lt_card
  constructor
  · intro k hk
    exact mem_lower.mpr fun y hy => (mem_lower.mp hk y hy).trans (hy i j h).le
  · intro H
    exact (hx i j h).not_ge (mem_lower.mp (H (mem_lower.mpr fun _ _ => le_rfl)) x hx)

lemma rank_act (σ : Equiv.Perm (Fin n)) (s : Face n) (b : Bool) (i : Fin n) :
    (lower (s.map (rename σ).toEmbedding) b (σ i)).card = (lower s b i).card := by
  suffices lower (s.map (rename σ).toEmbedding) b (σ i) =
      (lower s b i).map σ.toEmbedding by rw [this,Finset.card_map]
  ext k
  obtain ⟨j,rfl⟩ := σ.surjective k
  change _ ↔ σ.toEmbedding j ∈ _
  rw [Finset.mem_map',mem_lower,mem_lower]
  constructor
  · intro h x hx
    have hy : respects (s.map (rename σ).toEmbedding) b (x ∘ σ.symm) := by
      intro a c hac
      obtain ⟨a,rfl⟩ := σ.surjective a
      obtain ⟨c,rfl⟩ := σ.surjective c
      change (rename σ).toEmbedding (Sum.inl (a,c,b)) ∈ _ at hac
      simpa using hx a c ((Finset.mem_map' _).mp hac)
    simpa using h _ hy
  · intro h x hx
    exact h (x ∘ σ) (fun a c hac => hx _ _ (Finset.mem_map.mpr ⟨_,hac,rfl⟩))

def center (s : Face n) : Plane n := fun i =>
  ((lower s true i).card,(lower s false i).card)

lemma center_act (σ : Equiv.Perm (Fin n)) (s : Face n) (i : Fin n) :
    center (s.map (rename σ).toEmbedding) (σ i) = center s i := by
  simp only [center,rank_act]

lemma center_lt {s : Face n} {u : Block n 1} (hs : s ∈ flagsAt u)
    {i j : Fin n} {b : Bool} (h : Sum.inl (i,j,b) ∈ s) :
    axis (center s j) b < axis (center s i) b := by
  have hr : respects s b (fun k => axis (u.1.val k) b) := by
    intro a c hac
    have hp := ((positive _ _).mp (mem_flags.mp hs).2 _ hac).1
    cases b <;> exact sub_pos.mp hp
  have hl := rank_lt h hr
  cases b <;> exact Nat.cast_lt.mpr hl

lemma center_inj {s : Face n} {u : Block n 1} (hs : s ∈ flagsAt u) :
    Function.Injective (center s) := by
  intro i j e
  by_contra hij
  obtain ⟨b,h|h⟩ := (mem_flags.mp hs).1.1 i j hij
  · exact (center_lt hs h).ne (congrArg (fun z => axis z b) e.symm)
  · exact (center_lt hs h).ne (congrArg (fun z => axis z b) e)


def direction (s : Face n) (i : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun k => if Sum.inr (i,k,true) ∈ s then 1
    else if Sum.inr (i,k,false) ∈ s then -1 else 0

lemma direction_act (σ : Equiv.Perm (Fin n)) (s : Face n) (i : Fin n) :
    direction (s.map (rename σ).toEmbedding) (σ i) = direction s i := by
  have eq (k : Fin 2) (b : Bool) :
      Sum.inr (σ i,k,b) ∈ s.map (rename σ).toEmbedding ↔ Sum.inr (i,k,b) ∈ s :=
    Finset.mem_map' (rename σ).toEmbedding (a := Sum.inr (i,k,b)) (s := s)
  simp only [direction,eq]

lemma direction_eq {s : Face n} {u : Block n 1} (hs : s ∈ flagsAt u)
    {i : Fin n} {k : Fin 2} {b : Bool} (h : Sum.inr (i,k,b) ∈ s) :
    direction s i k = if b then 1 else -1 := by
  cases b with
  | true => simp [direction,h]
  | false =>
    have hp := (positive _ _).mp (mem_flags.mp hs).2
    have hn : Sum.inr (i,k,true) ∉ s := by
      intro ht
      exact (show 0 < (u.2 i).val k from (hp _ ht).1).not_ge
        (neg_pos.mp (hp _ h).1).le
    simp [direction,hn,h]

lemma direction_base {s : Face n} {u : Block n 1} (hs : s ∈ flagsAt u)
    {i : Fin n} (hi : u.2 i = (Spaces.sphere 1).point) :
    direction s i = (u.2 i).val := by
  have uniqueSign (k : Fin 2) (b : Bool) (h : Sum.inr (i,k,b) ∈ s) : k = 0 ∧ b = true := by
    have hp := ((positive _ _).mp (mem_flags.mp hs).2 _ h).1
    fin_cases k <;> cases b <;> simp [score,hi,Spaces.sphere,based,EuclideanSpace.single] at hp ⊢
    exact not_lt_of_ge zero_le_one hp
  obtain ⟨k,b,h⟩ := (mem_flags.mp hs).1.2 i
  obtain ⟨rfl,rfl⟩ := uniqueSign k b h
  apply PiLp.ext
  intro j
  by_cases hj : j = 0
  · subst j
    rw [direction_eq hs h,hi]
    simp [Spaces.sphere,based,EuclideanSpace.single]
  · have hn (b : Bool) : Sum.inr (i,j,b) ∉ s := fun e => hj (uniqueSign j b e).1
    simp [direction,hn,hi,Spaces.sphere,based,EuclideanSpace.single,hj]

end IndexGeometry.TOP05.JamesColumnCohomology.Flags

namespace IndexGeometry.TOP05.JamesColumnCohomology

theorem ofLifts (hl : ∀ n : ℕ, 2 ≤ n → Nonempty (Stable.Lift n 1)) (layers : Layers) :
    JamesColumnCohomologySpec.result :=
  ofLayers (Stable.represented (Stable.dominance hl)) layers

end IndexGeometry.TOP05.JamesColumnCohomology
namespace IndexGeometry.TOP05.JamesColumnCohomology.Flags
open JamesSplittingSpec JamesBonds.Product JamesBonds.Charts Convexity CategoryTheory
open JointGeometry.Spectra.Specs
open scoped Classical Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n : ℕ}
abbrev V := EuclideanSpace ℝ (Fin 2)
abbrev A (n : ℕ) := Plane n × (Fin n → V)
abbrev U (n : ℕ) := Block n 1
def embed (u : U n) : A n := (u.1.val,fun i => (u.2 i).val)
def corner (s : Face n) : A n := (center s,direction s)

def test (j : Test n) : A n →ₗ[ℝ] ℝ where
  toFun a := match j with
    | .inl (i,k,true) => (a.1 i).1 - (a.1 k).1
    | .inl (i,k,false) => (a.1 i).2 - (a.1 k).2
    | .inr (i,k,true) => a.2 i k
    | .inr (i,k,false) => -(a.2 i k)
  map_add' := by
    intro a b
    rcases j with (⟨i,k,_|_⟩|⟨i,k,_|_⟩) <;> simp <;> ring
  map_smul' := by
    intro c a
    rcases j with (⟨i,k,_|_⟩|⟨i,k,_|_⟩) <;> simp <;> ring

def fits (s : Face n) (a : A n) := ∀ j ∈ s, 0 < test j a

lemma fits_embed {s : Face n} {u : U n} (h : s ∈ flagsAt u) : fits s (embed u) := by
  intro j hj
  have e := ((positive _ _).mp (mem_flags.mp h).2 j hj).1
  rcases j with (⟨i,k,_|_⟩|⟨i,k,_|_⟩) <;> exact e

lemma fits_corner {s : Face n} {u : U n} (h : s ∈ flagsAt u) : fits s (corner s) := by
  rintro (⟨i,k,_|_⟩|⟨i,k,_|_⟩) hj
  · exact sub_pos.mpr (center_lt h hj)
  · exact sub_pos.mpr (center_lt h hj)
  · change 0 < - direction s i k
    rw [direction_eq h hj]
    norm_num
  · change 0 < direction s i k
    rw [direction_eq h hj]
    norm_num

def valid (a : A n) := Function.Injective a.1 ∧ ∀ i, a.2 i ≠ 0

lemma valid_of {s : Face n} {a : A n} (hs : good s) (ha : fits s a) : valid a := by
  constructor
  · intro i j e
    by_contra hij
    obtain ⟨b,h|h⟩ := hs.1 i j hij
    all_goals
      have hp := ha _ h
      cases b <;> simp [test,e] at hp
  · intro i e
    obtain ⟨k,b,h⟩ := hs.2 i
    have hp := ha _ h
    cases b <;> simp [test,e] at hp

def pack (a : A n) (ha : valid a) : U n :=
  (⟨a.1,ha.1⟩,fun i => ⟨‖a.2 i‖⁻¹ • a.2 i,by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (ha.2 i))⟩)

lemma cont_pack {X : Type} [TopologicalSpace X] {a : X → A n} (hc : Continuous a)
    (ha : ∀ x, valid (a x)) : Continuous (fun x => pack (a x) (ha x)) := by
  apply Continuous.prodMk (hc.fst.subtype_mk _)
  apply continuous_pi
  intro i
  have hi := (continuous_apply i).comp hc.snd
  exact ((hi.norm.inv₀ fun x => norm_ne_zero_iff.mpr ((ha x).2 i)).smul hi).subtype_mk _

lemma pack_label {a : A n} (ha : valid a) (i : Fin n) (x : Spaces.sphere 1)
    (hx : a.2 i = x.val) : (pack a ha).2 i = x := by
  apply Subtype.ext
  change ‖a.2 i‖⁻¹ • a.2 i = x.val
  have he := x.property
  rw [Metric.mem_sphere,dist_zero_right] at he
  rw [hx,he,inv_one,one_smul]

def dim (u : U n) := (flagsAt u).card - 1
abbrev Ix (u : U n) := Fin (dim u + 1)
abbrev D (u : U n) := StdSimplex ℝ (Ix u)

lemma sort_enum {X : Type} [Fintype X] {k : ℕ} (f : X → ℕ) (hi : Function.Injective f)
    (hc : Fintype.card X = k) : ∃ e : Fin k ≃ X, StrictMono (fun i => f (e i)) := by
  let := LinearOrder.lift' f hi
  let e := Fintype.orderIsoFinOfCardEq X hc
  have h := e.strictMono
  exact ⟨e.toEquiv,h⟩

lemma enum_exists (u : U n) :
    ∃ e : Ix u ≃ ↥(flagsAt u), StrictMono (fun i => (e i).val.card) := by
  let f : ↥(flagsAt u) → ℕ := fun s => s.val.card
  have inj : Function.Injective f := by
    intro s t he
    exact Subtype.ext (Finset.Subset.antisymm ((flag_order s.property t.property).mpr he.le)
      ((flag_order t.property s.property).mpr he.ge))
  have hc : Fintype.card ↥(flagsAt u) = dim u + 1 := by
    rw [Fintype.card_coe,dim,Nat.sub_add_cancel (Finset.card_pos.mpr ⟨_,last_mem u⟩)]
  exact sort_enum f inj hc

def enum (u : U n) := (enum_exists u).choose
def face (u : U n) (i : Ix u) := (enum u i).val
lemma active (u : U n) (i : Ix u) : face u i ∈ flagsAt u := (enum u i).property
lemma ordered (u : U n) : StrictMono (fun i => (face u i).card) := (enum_exists u).choose_spec
lemma first_le (u : U n) (i : Ix u) : face u 0 ⊆ face u i :=
  (flag_order (active u 0) (active u i)).mpr ((ordered u).monotone (Fin.zero_le i))

def pt (u v : U n) (h : flagsAt u ⊆ flagsAt v) : D v where
  weights := Finsupp.equivFunOnFinite.symm (fun i => coord u (face v i))
  nonneg i := by simpa using coord_nonneg u (face v i)
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    exact (Equiv.sum_comp (enum v) (fun i => coord u i.val)).trans
      ((Finset.sum_attach _ _).trans (sum_coord u v h))

lemma pt_apply (u v : U n) (h : flagsAt u ⊆ flagsAt v) (i : Ix v) :
    (pt u v h).weights i = coord u (face v i) := rfl

def blend (u : U n) (t : D u) : A n :=
  ∑ i, t.weights i • corner (face u i)

lemma cont_blend (u : U n) : Continuous (blend u) :=
  continuous_finsetSum _ fun i _ => (StdSimplex.continuous_weights_apply ℝ i).smul continuous_const

lemma fits_blend (u : U n) (t : D u) : fits (face u 0) (blend u t) := by
  intro j hj
  unfold blend
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]
  have h (i : Ix u) := fits_corner (active u i) j (first_le u i hj)
  obtain ⟨i,hi⟩ := t.support_weights_nonempty
  exact Finset.sum_pos' (fun i _ => mul_nonneg (t.weights_nonneg i) (h i).le)
    ⟨i,Finset.mem_univ _,mul_pos (lt_of_le_of_ne (t.weights_nonneg i)
      (Finsupp.mem_support_iff.mp hi).symm) (h i)⟩

lemma blend_valid (u : U n) (t : D u) : valid (blend u t) :=
  valid_of (mem_flags.mp (active u 0)).1 (fits_blend u t)

def avg (u : U n) := blend u (pt u u (by rfl))

def move (t : unitInterval) (u : U n) := (1-t.val) • avg u + t.val • embed u

lemma move_valid (t : unitInterval) (u : U n) : valid (move t u) := by
  apply valid_of (mem_flags.mp (active u 0)).1
  intro j hj
  have h : 0 < test j (avg u) := fits_blend u _ j hj
  have h' := fits_embed (active u 0) j hj
  rw [move,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rcases t.property.1.eq_or_lt with e|e
  · simpa [← e]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) h.le)
      (mul_pos e h')


def permA (σ : Equiv.Perm (Fin n)) : A n →ₗ[ℝ] A n where
  toFun a := (a.1 ∘ σ,a.2 ∘ σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma corner_perm (σ : Equiv.Perm (Fin n)) (s : Face n) :
    corner (s.map (rename σ.symm).toEmbedding) = permA σ (corner s) := by
  apply Prod.ext
  · funext i
    simpa [corner,permA] using center_act σ.symm s (σ i)
  · funext i
    simpa [corner,permA] using direction_act σ.symm s (σ i)

lemma pack_perm (σ : Equiv.Perm (Fin n)) {a b : A n} (ha : valid a) (hb : valid b)
    (e : b = permA σ a) : pack b hb = act σ (pack a ha) := by subst b; rfl

abbrev obj (u : U n) := SimplexCategory.mk (dim u)

structure Change (u v : U n) (σ : Equiv.Perm (Fin n)) where
  f : obj u ⟶ obj v
  inj : Function.Injective f
  faces : ∀ i, face v (f i) = (face u i).map (rename σ.symm).toEmbedding

def changeOf {u v : U n} (σ : Equiv.Perm (Fin n))
    (h : flagsAt (act σ u) ⊆ flagsAt v) : Change u v σ := by
  let g : Ix u → Ix v := fun i => (enum v).symm ⟨_,h (flag_act σ (active u i))⟩
  have eq (i) : face v (g i) = (face u i).map (rename σ.symm).toEmbedding :=
    congrArg Subtype.val ((enum v).apply_symm_apply _)
  have hg : StrictMono g := by
    intro i j hij
    apply (ordered v).lt_iff_lt.mp
    rw [eq,eq,Finset.card_map,Finset.card_map]
    exact ordered u hij
  exact ⟨SimplexCategory.Hom.mk ⟨g,hg.monotone⟩,hg.injective,eq⟩

variable {u v : U n} {σ : Equiv.Perm (Fin n)}

lemma Change.blend_map (c : Change u v σ) (t : D u) :
    blend v (t.map c.f) = permA σ (blend u t) := by
  unfold blend
  rw [map_sum]
  simp only [map_smul,StdSimplex.weights_map]
  rw [← Finsupp.sum_fintype _ (fun i a => a • corner (face v i)) (by simp),
    Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul]),
    Finsupp.sum_fintype _ _ (by simp)]
  simp only [c.faces,corner_perm]

lemma Change.pt_map (c : Change u v σ) (h : flagsAt (act σ u) ⊆ flagsAt v) :
    (pt u u (by rfl)).map c.f = pt (act σ u) v h := by
  apply StdSimplex.ext
  ext j
  rw [StdSimplex.weights_map,pt_apply]
  by_cases hj : j ∈ Set.range c.f
  · obtain ⟨i,rfl⟩ := hj
    rw [Finsupp.mapDomain_apply_of_injective c.inj,pt_apply,c.faces,coord_act]
  rw [Finsupp.mapDomain_of_notMem_range _ _ hj]
  by_contra he
  have hw : 0 < weight (face v j) (score (act σ u)) := by
    have hn : weight (face v j) (score (act σ u)) ≠ 0 :=
      fun ez => he (by simp [coord,ez])
    exact lt_of_le_of_ne (le_max_left _ _) hn.symm
  have ht := flag_act σ.symm (mem_flags.mpr ⟨(mem_flags.mp (active v j)).1,hw⟩)
  have ea : act σ.symm (act σ u) = u := by
    apply Prod.ext
    · exact Subtype.ext (funext fun i => congrArg u.1.val (σ.apply_symm_apply i))
    · exact funext fun i => congrArg u.2 (σ.apply_symm_apply i)
  rw [ea] at ht
  let i := (enum u).symm ⟨_,ht⟩
  have ef : face u i = (face v j).map (rename σ).toEmbedding :=
    congrArg Subtype.val ((enum u).apply_symm_apply _)
  apply hj
  refine ⟨i,(enum v).injective (Subtype.ext ?_)⟩
  change face v (c.f i) = face v j
  rw [c.faces,ef,Finset.map_map]
  have e : (rename σ).toEmbedding.trans (rename σ.symm).toEmbedding =
      Function.Embedding.refl (Test n) := by
    ext x
    exact (rename σ).symm_apply_apply x
  rw [e,Finset.map_refl]


lemma patch_cont {Y : Type} [TopologicalSpace Y] (f : U n → Y)
    (h : ∀ v : U n, Continuous (fun u : {u : U n // flagsAt u ⊆ flagsAt v} => f u.val)) :
    Continuous f := by
  rw [continuous_iff_isClosed]
  intro t ht
  let S : Set.range (flagsAt (n := n)) → Set (U n) := fun F => {u | flagsAt u ⊆ F.val}
  have eq : f ⁻¹' t = ⋃ F, S F ∩ f ⁻¹' t := by
    ext u
    exact ⟨fun hu => Set.mem_iUnion.mpr ⟨⟨_,u,rfl⟩,Finset.Subset.refl _,hu⟩,fun hu =>
      (Set.mem_iUnion.mp hu).choose_spec.2⟩
  rw [eq]
  apply isClosed_iUnion_of_finite
  rintro ⟨_,v,rfl⟩
  exact ContinuousOn.preimage_isClosed_of_isClosed
    (continuousOn_iff_continuous_domRestrict.mpr (h v)) (closed_patch _) ht

lemma cont_pt (v : U n) :
    Continuous fun u : {u : U n // flagsAt u ⊆ flagsAt v} => pt u.val v u.property := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
  exact continuous_pi fun i => (continuous_coord (face v i)).comp continuous_subtype_val

lemma avg_patch (h : flagsAt u ⊆ flagsAt v) : avg u = blend v (pt u v h) := by
  let c := changeOf (u := u) (v := v) (Equiv.refl _) h
  have e := c.blend_map (pt u u (by rfl))
  rw [c.pt_map h] at e
  exact e.symm

lemma avg_act (σ : Equiv.Perm (Fin n)) (u : U n) :
    avg (act σ u) = permA σ (avg u) := by
  let c := changeOf (u := u) (v := act σ u) σ (by rfl)
  have e := c.blend_map (pt u u (by rfl))
  rw [c.pt_map (by rfl)] at e
  exact e

lemma cont_avg : Continuous (avg (n := n)) := by
  apply patch_cont
  intro v
  exact ((cont_blend v).comp (cont_pt v)).congr fun u => (avg_patch u.property).symm

lemma cont_move : Continuous fun z : unitInterval × U n => move z.1 z.2 := by
  have he : Continuous (embed (n := n)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_pi fun i => continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
  have ht : Continuous fun z : unitInterval × U n => z.1.val :=
    continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.sub ht).smul (cont_avg.comp continuous_snd)).add
    (ht.smul (he.comp continuous_snd))

lemma blend_base (t : D u) {i : Fin n} (hi : u.2 i = (Spaces.sphere 1).point) :
    (blend u t).2 i = (u.2 i).val := by
  let l : A n →ₗ[ℝ] V := (LinearMap.proj i).comp (LinearMap.snd _ _ _)
  change l (∑ j, t.weights j • corner (face u j)) = _
  rw [map_sum]
  have he (j) : l (corner (face u j)) = (u.2 i).val := direction_base (active u j) hi
  simp only [map_smul,he,← Finset.sum_smul,t.total_of_fintype,one_smul]

open LinearizeSpec OrientedSphereModel
abbrev X (n : ℕ) := power n 1
abbrev sing (n : ℕ) := TopCat.toSSet.obj (X n).space

def chart (u : U n) : C(D u, X n) :=
  ⟨fun t => label (pack (blend u t) (blend_valid u t)),
    (continuous_quot_mk.comp continuous_inl).comp (cont_pack (cont_blend u) (blend_valid u))⟩

def simplex (u : U n) : (sing n).obj (Opposite.op (obj u)) :=
  (TopCat.toSSetObjEquiv _ _).symm (chart u)

lemma Change.simplex_map_eq (c : Change u v σ) :
    (sing n).map c.f.op (simplex v) = simplex u := by
  apply (TopCat.toSSetObjEquiv _ _).injective
  apply ContinuousMap.ext
  intro t
  change chart v (t.map c.f) = chart u t
  unfold chart
  change label (pack _ _) = label (pack _ _)
  rw [pack_perm σ (blend_valid u t) _ (c.blend_map t)]
  exact (label_act _ _).symm

def liftPt (u : U n) : Stable.resolution (X n) :=
  atSimplex _ _ (simplex u) (pt u u (by rfl))

lemma change_lift (h : flagsAt (act σ u) ⊆ flagsAt v) :
    liftPt u = atSimplex _ _ (simplex v) (pt (act σ u) v h) := by
  let c := changeOf (u := u) σ h
  unfold liftPt
  rw [← c.simplex_map_eq, simplex_map]
  exact congrArg (atSimplex _ _ (simplex v)) (c.pt_map h)

lemma cont_lift : Continuous (liftPt (n := n)) := by
  apply patch_cont
  intro v
  exact ((atSimplex _ _ (simplex v)).continuous.comp (cont_pt v)).congr
    fun u => (change_lift (u := u.val) (σ := Equiv.refl _) u.property).symm

lemma eval_lift (u : U n) :
    sSetTopAdj.counit.app (X n).space (liftPt u) =
    label (pack (avg u) (blend_valid u _)) := by
  have h : sSetTopAdj.homEquiv (sing n) (X n).space (sSetTopAdj.counit.app (X n).space) =
      𝟙 (sing n) := by
    rw [Adjunction.homEquiv_unit]
    exact sSetTopAdj.right_triangle_components _
  exact congrArg (fun f => TopCat.toSSetObjEquiv (X n).space _ (f.app _ (simplex u))
    (pt u u (by rfl))) h

lemma lift_base (u : U n) (i : Fin n) (hi : u.2 i = (Spaces.sphere 1).point) :
    liftPt u = (Stable.resolution (X n)).point := by
  let a : (sing n) _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm (X n).point
  let f : obj u ⟶ ⦋0⦌ := SimplexCategory.Hom.mk ⟨fun _ => 0,monotone_const⟩
  have eq : simplex u = (sing n).map f.op a := by
    apply (TopCat.toSSetObjEquiv _ _).injective
    apply ContinuousMap.ext
    intro t
    change label (pack (blend u t) (blend_valid u t)) = (X n).point
    exact Quot.sound (Identify.collapse _ _ i
      ((pack_label (blend_valid u t) i _ (blend_base t hi)).trans hi))
  unfold liftPt
  rw [eq,simplex_map,Linearize.Real.chart_eq]
  apply congrArg (fun z => SSet.toTop.map (SSet.yonedaEquiv.symm a) z)
  exact Subsingleton.elim _ _

def lift (n : ℕ) : Stable.Lift n 1 where
  sectionMap := {
    val := ⟨liftPt,cont_lift⟩
    perm := fun σ u => change_lift (u := u) (v := act σ u) (σ := σ) (by rfl)
    fat := lift_base }
  deform := ⟨fun z => pack (move z.1 z.2) (move_valid _ _),
    cont_pack cont_move (fun z => move_valid z.1 z.2)⟩
  perm t σ u := by
    apply pack_perm σ (move_valid t u) (move_valid t (act σ u))
    rw [move,move,avg_act,map_add,map_smul,map_smul]
    rfl
  fat t u i hi := by
    refine (pack_label (move_valid t u) i (u.2 i) ?_).trans hi
    change (1-t.val) • (avg u).2 i + t.val • (u.2 i).val = _
    have e : (avg u).2 i = (u.2 i).val := blend_base _ hi
    rw [e,← add_smul,sub_add_cancel,one_smul]
  start u := by
    change label (pack _ (move_valid 0 u)) = sSetTopAdj.counit.app (X n).space (liftPt u)
    rw [eval_lift]
    have e : move 0 u = avg u := by simp [move]
    exact congrArg label (show pack _ (move_valid 0 u) = pack _ (blend_valid u _) from by
      congr 1)
  finish u := by
    have e : move 1 u = embed u := by simp [move]
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst e)
    · funext i
      exact pack_label (move_valid 1 u) i (u.2 i) (congrArg (fun a => a.2 i) e)

end IndexGeometry.TOP05.JamesColumnCohomology.Flags

namespace IndexGeometry.TOP05.JamesColumnCohomology
theorem represented : Represented :=
  Stable.represented (Stable.dominance (fun n _ => ⟨Flags.lift n⟩))

theorem ofOrdinaryLayers (hl : Layers) : JamesColumnCohomologySpec.result :=
  ofLayers represented hl
end IndexGeometry.TOP05.JamesColumnCohomology

namespace IndexGeometry.TOP05.JamesBonds.Charts.Relative

/-- Pass from the geometric boundary on single shapes to the full word
differential using the multiplicity of the ordered cuts. -/
theorem signedBasis {n : ℕ} (hn : 0 < n) (G : Type) [AddCommGroup G] :
    ∃ B : Basis n G, Incidences B := by
  obtain ⟨B,hB⟩ := cochainBoundary n hn G (fun k => short n k G)
  exact ⟨B,incidences_of_local (B := B) hB⟩

end IndexGeometry.TOP05.JamesBonds.Charts.Relative

namespace IndexGeometry.TOP05.JamesColumnCohomology
open JamesBonds.Charts.Relative

theorem layers : Layers := by
  intro p hp n G _ _
  have hn := Nat.mul_pos hp.pos (Nat.succ_pos n)
  exact ⟨Boundary.concentrated hn G,signedBasis hn G⟩

/-- Identify the stable mapping group with the homology of the column complex. -/
theorem comparison : Comparison :=
  comparisonOfLayers represented layers

theorem result : JamesColumnCohomologySpec.result :=
  ofComparison comparison

end IndexGeometry.TOP05.JamesColumnCohomology
