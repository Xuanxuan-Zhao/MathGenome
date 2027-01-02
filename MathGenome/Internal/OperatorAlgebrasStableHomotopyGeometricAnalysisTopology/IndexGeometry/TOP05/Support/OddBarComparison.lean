import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddBarEvaluation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddBarKunneth
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddBarDifferential
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddPower
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMRepresent
import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddBarComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddBarGeometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ProductsRelativeLaws
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Bockstein
noncomputable section
namespace IndexGeometry.TOP05.UniversalOddUpperBound
open UniversalHomologySpec OddPowerSpec EMRepresentSpec ProductSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {p n d : ℕ}
open CategoryTheory
section Primitive
open JointGeometry.Spectra.Specs SmashSpec
open P202Specs.RelativeSingularChains (Pair)
variable {P : Powers.{0} p} {B : Beta.{0} p}

lemma PrimitiveOn.grade {X : Pair.{0}} {f g j : X ⟶ space p n} {a : Group p n d}
    (h : PrimitiveOn f g j a) {m : ℕ} (e : d = m) :
    PrimitiveOn f g j (regrade e a) := by subst m; exact h

lemma primitive_word (hp : p ≠ 2) (hP : Laws P)
    (hB : ∀ {U V : Pair.{0}} (u : U ⟶ V) (m : ℕ) x,
      B U m (hPull u (ZMod p) m x) = hPull u (ZMod p) (m+1) (B V m x))
    {X : Pair.{0}} {f g j : X ⟶ space p n} {a : Group p n n}
    (h : PrimitiveOn f g j a) (w : Word) :
    PrimitiveOn f g j (act (powers P B n hp) a w) := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    rw [act]
    apply PrimitiveOn.grade
    unfold powers at ih ⊢
    split
    · apply PrimitiveOn.grade
      unfold PrimitiveOn at *
      rw [← hB,← hB,← hB,ih,map_add]
    · apply PrimitiveOn.grade
      unfold PrimitiveOn at *
      rw [← hP.1,← hP.1,← hP.1,ih,map_add]

theorem primitive_universal (ι : Family.{0}) (hr : Represents ι)
    (hp : p ≠ 2) (hP : Laws P)
    (hB : IsBeta B)
    {X : BasedSpace.{0}} (hc : Nonempty (Spaces.basedCells X))
    (f g j : BasedMap X (K (ZMod p) n))
    (hj : ∀ x, j x =
      (show LinearizeSpec.SumAt (ZMod p) (LinearizeSpec.S n).point from f x) +
      (show LinearizeSpec.SumAt (ZMod p) (LinearizeSpec.S n).point from g x))
    (w : Word) :
    PrimitiveOn (pointed f) (pointed g) (pointed j)
      (act (powers P B n hp) (ι (ZMod p) n) w) := by
  obtain ⟨_,_,ha,_⟩ := hr (ZMod p) n X hc
  obtain ⟨s,_,_,hs⟩ := hB
  refine primitive_word (B := B) hp hP ?_ (ha f g j hj) w
  intro U V u m x
  exact Bockstein.pull_natural u (hs U m) (hs V m) x


variable {X : Pair.{0}}

lemma transport_pull {m : ℕ} (e : d = m) (j : X ⟶ space p n) (x : Group p n d) :
    hPull j (ZMod p) _ (regrade e x) = regrade e (hPull j (ZMod p) _ x) := by
  subst m; rfl


lemma natural_cup {Y : Pair.{0}} (j : X ⟶ Y) {c : Cups p Y} {b : Cups p X}
    (hc : IsCup c) (hb : IsCup b) (r s : ℕ) (y : Coh p Y r) (z : Coh p Y s) :
    hPull j (ZMod p) (r+s) (c r s y z) =
      b r s (hPull j (ZMod p) r y) (hPull j (ZMod p) s z) := by
  obtain ⟨u,rfl⟩ := RelativeLaws.reps Y (ZMod p) r y
  obtain ⟨v,rfl⟩ := RelativeLaws.reps Y (ZMod p) s z
  obtain ⟨t,ht,et⟩ := hc r s u v
  obtain ⟨a,ha,ea⟩ := hb r s
    (HomologicalComplex.cyclesMap (relPull j (ZMod p)) (r : ℤ) u)
    (HomologicalComplex.cyclesMap (relPull j (ZMod p)) (s : ℤ) v)
  rw [← et,RelativeLaws.rClass_pull,RelativeLaws.rClass_pull,RelativeLaws.rClass_pull,← ea]
  apply congrArg (rClass X (ZMod p) (r+s))
  have e : Function.Injective (rVal X (ZMod p) (r+s)) := by
    intro a₁ a₂ h
    apply (ModuleCat.mono_iff_injective ((RC X (ZMod p)).iCycles ((r+s : ℕ) : ℤ))).mp inferInstance
    apply LinearMap.ext
    intro x
    obtain ⟨w,rfl⟩ := (RelativeLaws.coordinates X (r+s)).1 x
    exact DFunLike.congr_fun h w
  apply e
  rw [RelativeLaws.rVal_pull,ht,RelativeLaws.cup_pull,ha,RelativeLaws.rVal_pull,RelativeLaws.rVal_pull]

lemma product_coproduct (c : Cups p (space p n)) (b : Cups p X)
    (f g j : X ⟶ space p n) (A : Action p n) (x : Group p n n)
    (hc₀ : IsCup c) (hb : IsCup b)
    (ha : ∀ w, PrimitiveOn f g j (act A x w))
    (l : List Word) :
    hPull j (ZMod p) (total p n l) (UniversalHomologySpec.product c A x l) =
      multiply (n := n) b (fun w => hPull f (ZMod p) _ (act A x w) +
        hPull g (ZMod p) _ (act A x w)) l := by
  have hc := natural_cup j hc₀ hb
  unfold PrimitiveOn at ha
  induction l with
  | nil => exact map_zero _
  | cons w l ih =>
    cases l with
    | nil => rw [UniversalHomologySpec.product,multiply,transport_pull,ha]
    | cons v l =>
      rw [UniversalHomologySpec.product,multiply]
      change hPull j (ZMod p) (degree p n w + total p n (v::l)) _ = _
      refine (hc (degree p n w) (total p n (v::l)) (act A x w) (UniversalHomologySpec.product c A x (v::l))).trans ?_
      rw [ha,ih]
      rfl


theorem monomial_coproduct (ι : Family.{0}) (hr : Represents ι)
    (hp : p ≠ 2) (hP : Laws P) (hB : IsBeta B)
    {Y : BasedSpace.{0}} (hc : Nonempty (Spaces.basedCells Y))
    (f g j : BasedMap Y (K (ZMod p) n))
    (hj : ∀ x, j x =
      (show LinearizeSpec.SumAt (ZMod p) (LinearizeSpec.S n).point from f x) +
      (show LinearizeSpec.SumAt (ZMod p) (LinearizeSpec.S n).point from g x))
    {c : Cups p (space p n)} (hc₀ : IsCup c) {b : Cups p (pt Y)} (hb : IsCup b)
    (m : Monomial p n d) :
    let a := ι (ZMod p) n
    let A := powers P B n hp
    pullH j (ZMod p) d (monomialValue c A a m) =
      regrade m.property.2.2.2 (multiply (n := n) b (fun w =>
        pullH f (ZMod p) _ (act A a w) + pullH g (ZMod p) _ (act A a w)) m.val) := by
  intro a A
  unfold monomialValue pullH
  rw [transport_pull]
  exact congrArg (regrade m.property.2.2.2)
    (product_coproduct c b (pointed f) (pointed g) (pointed j) A a hc₀ hb
      (primitive_universal ι hr hp hP hB hc f g j hj) m.val)
end Primitive


namespace Column
open HomologicalComplex₂ CategoryTheory.Limits
abbrev Double := HomologicalComplex₂ (ModuleCat.{0} ℤ) (.down ℕ) (.down ℕ)
abbrev Co (K : Double) (p i j : ℕ) := (K.X i).X j ⟶ ModuleCat.of ℤ (ZMod p)
abbrev Tot (K : Double) := K.total (.down ℕ)
abbrev TC (K : Double) (p d : ℕ) := (Tot K).X d ⟶ ModuleCat.of ℤ (ZMod p)
variable {K : Double} {i j k : ℕ}

def part (t : TC K p d) (i j : ℕ) (e : i+j=d) : Co K p i j :=
  K.ιTotal (.down ℕ) i j d e ≫ t

def H (t : TC K p d) (i j : ℕ) : Co K p i j := K.d₁ (.down ℕ) i j d ≫ t
def V (t : TC K p d) (i j : ℕ) : Co K p i j := K.d₂ (.down ℕ) i j d ≫ t

lemma part_d (t : TC K p d) (e : i+j=k) :
    part (K := K) (p := p) ((Tot K).d k d ≫ t) i j e = H t i j + V t i j := by
  unfold part H V Tot
  rw [← Category.assoc, total_d, Preadditive.comp_add, ι_D₁, ι_D₂, Preadditive.add_comp]

lemma H_zero (t : TC K p d) : H t 0 j = 0 := by
  unfold H
  rw [d₁_eq_zero,zero_comp]
  change ¬ _ + 1 = (0 : ℕ)
  omega

lemma V_zero (t : TC K p d) : V t i 0 = 0 := by
  unfold V
  rw [d₂_eq_zero,zero_comp]
  change ¬ _ + 1 = (0 : ℕ)
  omega

lemma H_succ (t : TC K p d) (e : i+j=d) :
    H t (i+1) j = (K.d (i+1) i).f j ≫ part t i j e := by
  unfold H part
  rw [d₁_eq _ _ (show (ComplexShape.down ℕ).Rel (i+1) i from rfl) _ _ e]
  rw [show ComplexShape.ε₁ (.down ℕ) (.down ℕ) (.down ℕ) (i+1,j) = 1 from rfl]
  rw [one_smul, Category.assoc]

lemma V_succ (t : TC K p d) (e : i+j=d) :
    V t i (j+1) = ((-1 : ℤˣ)^i) • ((K.X i).d (j+1) j ≫ part t i j e) := by
  unfold V part
  rw [d₂_eq _ _ _ (show (ComplexShape.down ℕ).Rel (j+1) j from rfl) _ e,
    Linear.units_smul_comp, Category.assoc]
  rfl

def Below (t : TC K p d) (i : ℕ) : Prop :=
  ∀ r s (e : r+s=d), r < i → part t r s e = 0

lemma Below.horizontal {t : TC K p d} (h : Below t i) {r s : ℕ}
    (e : r+s=d+1) (hr : r ≤ i) : H t r s = 0 := by
  cases r with
  | zero => exact H_zero t
  | succ r => rw [H_succ t (by omega : r+s=d),h r s _ (by omega),comp_zero]

lemma closed_parts (x : Cocycles (Tot K) d (ZMod p)) (e : i+j=d+1) :
    H (K := K) (p := p) x.val i j + V (K := K) (p := p) x.val i j = 0 := by
  rw [← part_d _ e,x.property]
  exact comp_zero

lemma leading_closed (x : Cocycles (Tot K) d (ZMod p))
    (hx : Below (K := K) (p := p) x.val i) (e : i+j=d) :
    (K.X i).d (j+1) j ≫ part (K := K) (p := p) x.val i j e = 0 := by
  have h := closed_parts (K := K) x (show i+(j+1)=d+1 by omega)
  rw [hx.horizontal (by omega) le_rfl,zero_add,V_succ _ e] at h
  exact (smul_eq_zero_iff_eq _).mp h

def Exact (a : Co K p i j) : Prop :=
  ∃ b : Co K p i (j-1), a = (K.X i).d j (j-1) ≫ b

lemma leading_horizontal (x : Cocycles (Tot K) d (ZMod p)) (e : i+j=d) :
    Exact (K := K) (p := p)
      ((K.d (i+1) i).f j ≫ part (K := K) (p := p) x.val i j e) := by
  have h := closed_parts (K := K) x (show i+1+j=d+1 by omega)
  rw [H_succ _ e] at h
  cases j with
  | zero =>
    rw [V_zero,add_zero] at h
    exact ⟨0,by rw [h,comp_zero]⟩
  | succ j =>
    rw [V_succ _ (by omega : i+1+j=d)] at h
    refine ⟨-(((-1 : ℤˣ)^(i+1)) • part (K := K) (p := p) x.val (i+1) j (by omega)),?_⟩
    rw [Preadditive.comp_neg,Linear.comp_units_smul]
    exact eq_neg_of_add_eq_zero_left h

def single (a : Co K p i j) (_e : i+j=k) : TC K p k :=
  K.totalDesc (c₁₂ := .down ℕ) (i₁₂ := k) fun r s _ =>
    if h : (r,s) = (i,j) then by cases Prod.mk.inj h with | intro hr hs => subst r; subst s; exact a
    else 0

lemma part_single (a : Co K p i j) (e : i+j=k) :
    part (single a e) i j e = a := by
  unfold part single
  rw [ι_totalDesc,dite_eq_left rfl]

lemma below_single (a : Co K p i j) (e : i+j=k) : Below (single a e) i := by
  intro r s f hr
  unfold part single
  rw [ι_totalDesc,dite_eq_right (by simp [hr.ne])]

lemma Below.coboundary {t : TC K p k} (h : Below t i) :
    Below (K := K) (p := p) ((Tot K).d (k+1) k ≫ t) i := by
  intro r s e hr
  rw [part_d,h.horizontal e hr.le,zero_add]
  cases s with
  | zero => exact V_zero _
  | succ s => rw [V_succ t (by omega : r+s=k),h r s _ hr,comp_zero,smul_zero]

def Liftable (a : Co K p i j) (e : i+j=k+1) : Prop :=
  ∃ t : TC K p k, Below (K := K) (p := p) ((Tot K).d (k+1) k ≫ t) i ∧
    part (K := K) (p := p) ((Tot K).d (k+1) k ≫ t) i j e = a

lemma lift_zero (e : i+j=k+1) : Liftable (K := K) (p := p) 0 e := by
  refine ⟨0,?_,?_⟩
  · intro r s f hr
    simp [part]
  · simp [part]

lemma Liftable.add {a b : Co K p i j} {e : i+j=k+1} (ha : Liftable a e) (hb : Liftable b e) :
    Liftable (a+b) e := by
  obtain ⟨t,ht,rfl⟩ := ha
  obtain ⟨u,hu,rfl⟩ := hb
  refine ⟨t+u,?_,?_⟩
  · intro r s f hr
    unfold part
    rw [Preadditive.comp_add,Preadditive.comp_add]
    exact (congrArg₂ (· + ·) (ht r s f hr) (hu r s f hr)).trans (zero_add _)
  · unfold part
    rw [Preadditive.comp_add,Preadditive.comp_add]

lemma lift_exact {a : Co K p i j} (h : Exact a) (e : i+j=k+1) : Liftable a e := by
  obtain ⟨b,rfl⟩ := h
  cases j with
  | zero =>
    rw [HomologicalComplex.shape _ _ _ (by decide : ¬(ComplexShape.down ℕ).Rel 0 0),zero_comp]
    exact lift_zero e
  | succ j =>
    let t := single (K := K) (p := p) (i := i) (j := j) (((-1 : ℤˣ)^i)⁻¹ • b)
      (by omega : i+j=k)
    have ht : Below t i := below_single _ _
    refine ⟨t,ht.coboundary,?_⟩
    rw [part_d,ht.horizontal e le_rfl,zero_add,V_succ t (by omega : i+j=k)]
    unfold t
    rw [part_single,Linear.comp_units_smul,smul_inv_smul]
    rfl

lemma lift_horizontal (a : Cocycles (K.X i) j (ZMod p)) (e : i+1+j=k+1) :
    Liftable (K := K) (p := p) ((K.d (i+1) i).f j ≫ a.val) e := by
  have f : i+j=k := by omega
  let t := single (K := K) (p := p) a.val f
  have ht : Below t i := below_single _ _
  refine ⟨t,?_,?_⟩
  · intro r s g hr
    by_cases h : r < i
    · exact ht.coboundary r s g h
    have : r = i := by omega
    subst r
    have : s = j+1 := by omega
    subst s
    rw [part_d,ht.horizontal g le_rfl,zero_add,V_succ t f]
    unfold t
    rw [part_single,a.property,smul_zero]
  · rw [part_d,H_succ t f]
    have hv : V t (i+1) j = 0 := by
      cases j with
      | zero => exact V_zero _
      | succ j =>
        rw [V_succ t (by omega : i+1+j=k)]
        unfold part t single
        rw [ι_totalDesc,dite_eq_right (by simp),comp_zero,smul_zero]
    rw [hv,add_zero]
    unfold t
    rw [part_single]

abbrev Z (K : Double) (p i j : ℕ) := Cocycles (K.X i) j (ZMod p)

def horiz (a : Z K p i j) : Z K p (i+1) j :=
  ⟨(K.d (i+1) i).f j ≫ a.val,by
    rw [← Category.assoc,← HomologicalComplex.Hom.comm,Category.assoc,a.property,comp_zero]⟩

def diff (a b : Z K p i j) : Z K p i j :=
  ⟨a.val - b.val,by rw [Preadditive.comp_sub,a.property,b.property,sub_zero]⟩

/-- Coordinates for vertical cohomology, intertwining the horizontal map. -/
structure Coordinates (K : Double) (p n j : ℕ) where
  read : ∀ i, Z K p i j → Cobar.V p n i j
  onto : ∀ i, Function.Surjective (read i)
  sub : ∀ i a b, read i (diff a b) = read i a - read i b
  kernel : ∀ i a, read i a = 0 ↔ Exact (K := K) (p := p) (i := i) (j := j) a.val
  faces : ∀ i a, read (i+1) (horiz a) = Cobar.δ p n i j (read i a)

lemma Coordinates.lift (c : Coordinates K p n j) (a b : Z K p i j)
    (h : Cobar.Boundary (c.read i a - c.read i b)) (e : i+j=k+1) :
    Liftable (K := K) (p := p) (a.val-b.val) e := by
  rw [← c.sub] at h
  cases i with
  | zero => exact lift_exact ((c.kernel 0 (diff a b)).mp h) e
  | succ i =>
    change ∃ v, Cobar.δ p n i j v = c.read _ _ at h
    obtain ⟨v,hv⟩ := h
    obtain ⟨u,rfl⟩ := c.onto i v
    have he := (c.kernel _ (diff (diff a b) (horiz u))).mp (by rw [c.sub,c.faces,hv,sub_self])
    have hl := (lift_exact he e).add (lift_horizontal u e)
    change Liftable (K := K) (p := p) (a.val-b.val-(horiz u).val+(horiz u).val) e at hl
    rwa [sub_add_cancel] at hl

abbrev Stage (K : Double) (p d i : ℕ) :=
  {x : Cocycles (Tot K) d (ZMod p) // Below (K := K) (p := p) x.val i}

def leading (x : Stage K p d i) (e : i+j=d) : Z K p i j :=
  ⟨part (K := K) (p := p) x.val.val i j e,leading_closed x.val x.property e⟩

def Coordinates.cycle (c : Coordinates K p n j) (x : Stage K p d i) (e : i+j=d) :
    Cobar.Cycles p n i j :=
  ⟨c.read i (leading x e),by
    rw [LinearMap.mem_ker,← c.faces,c.kernel]
    exact leading_horizontal (K := K) x.val e⟩

theorem compare (c : Coordinates K p n j) (e : i+j=k+1) :
    ∃ f : Stage K p (k+1) i → Cobar.Cycles p n i j,
      ∀ x y, Cobar.Boundary ((f x).val - (f y).val) →
        ∃ z : Stage K p (k+1) (i+1), ∃ t : TC K p k,
          x.val.val - y.val.val = (Tot K).d (k+1) k ≫ t + z.val.val := by
  refine ⟨fun x => c.cycle x e,?_⟩
  intro x y h
  obtain ⟨t,ht,he⟩ := c.lift (leading x e) (leading y e) h e
  let z : Cocycles (Tot K) (k+1) (ZMod p) :=
    ⟨x.val.val-y.val.val-(Tot K).d (k+1) k ≫ t,by
      rw [Preadditive.comp_sub,Preadditive.comp_sub,x.val.property,y.val.property,
        HomologicalComplex.d_comp_d_assoc,zero_comp,sub_zero,sub_zero]⟩
  refine ⟨⟨z,?_⟩,t,(add_sub_cancel _ _).symm⟩
  intro r s g hr
  change part (K := K) (p := p) (_ - _ ≫ t) r s g = 0
  unfold part
  rw [Preadditive.comp_sub,Preadditive.comp_sub,sub_eq_zero]
  by_cases hri : r < i
  · exact (congrArg₂ (· - ·) (x.property r s g hri) (y.property r s g hri)).trans
      ((sub_zero _).trans (ht r s g hri).symm)
  have : r = i := by omega
  subst r
  have : s = j := by omega
  subst s
  exact he.symm

section Normalize
open AlgebraicTopology DoldKan
open scoped Simplicial
abbrev Ch := ChainComplex (ModuleCat.{0} ℤ) ℕ
variable (Y : SimplicialObject Ch)
abbrev raw := (alternatingFaceMapComplex Ch).obj Y
abbrev norm := (normalizedMooreComplex Ch).obj Y
abbrev proj : raw Y ⟶ norm Y := PInftyToNormalizedMooreComplex Y
abbrev incl : norm Y ⟶ raw Y := inclusionOfMooreComplexMap Y

def pull {C D : Ch} (f : C ⟶ D) (a : Cocycles D j (ZMod p)) : Cocycles C j (ZMod p) :=
  ⟨f.f j ≫ a.val,by rw [← Category.assoc,← f.comm,Category.assoc,a.property,comp_zero]⟩

def extend (a : Z (norm Y) p i j) : Z (raw Y) p i j :=
  pull ((proj Y).f i) a

lemma extend_horiz (a : Z (norm Y) p i j) :
    extend Y (horiz a) = horiz (extend Y a) := by
  apply Subtype.ext
  have h := congrArg (fun f => HomologicalComplex.Hom.f f j) ((proj Y).comm (i+1) i)
  simp only [HomologicalComplex.comp_f] at h
  unfold extend horiz pull
  dsimp only
  rw [← Category.assoc,h,Category.assoc]

lemma extend_exact (a : Z (norm Y) p i j) :
    Exact (K := raw Y) (p := p) (i := i) (j := j) (extend Y a).val ↔
    Exact (K := norm Y) (p := p) (i := i) (j := j) a.val := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨((incl Y).f i).f (j-1) ≫ b,?_⟩
    have h : incl Y ≫ proj Y = 𝟙 _ := (splitMonoInclusionOfMooreComplexMap Y).id
    have g := congrArg (fun f : norm Y ⟶ norm Y => (f.f i).f j) h
    simp only [HomologicalComplex.comp_f,HomologicalComplex.id_f] at g
    rw [← Category.assoc,← HomologicalComplex.Hom.comm,Category.assoc,← hb]
    change _ = _ ≫ ((proj Y).f i).f j ≫ a.val
    rw [← Category.assoc,g,Category.id_comp]
  · rintro ⟨b,hb⟩
    refine ⟨((proj Y).f i).f (j-1) ≫ b,?_⟩
    change ((proj Y).f i).f j ≫ a.val = _
    rw [hb,← Category.assoc,HomologicalComplex.Hom.comm,Category.assoc]

lemma extend_degenerate (a : Z (norm Y) p (i+1) j) (r : Fin (i+1)) :
    (Y.σ r).f j ≫ (extend Y a).val = 0 := by
  have h : Y.σ r ≫ (proj Y).f (i+1) = 0 := by
    have g := congrArg (fun f => HomologicalComplex.Hom.f f (i+1))
      (PInfty_comp_PInftyToNormalizedMooreComplex Y)
    simp only [HomologicalComplex.comp_f] at g
    unfold proj
    rw [← g,← Category.assoc,σ_comp_PInfty,zero_comp]
  have g := congrArg (fun f => HomologicalComplex.Hom.f f j) h
  simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f_apply] at g
  change _ ≫ ((proj Y).f (i+1)).f j ≫ a.val = _
  rw [← Category.assoc,g,zero_comp]

lemma extend_surj (a : Z (raw Y) p (i+1) j)
    (h : ∀ r : Fin (i+1), ∃ b : Co (raw Y) p i (j-1),
      (Y.σ r).f j ≫ a.val = (Y _⦋i⦌).d j (j-1) ≫ b) :
    Exact (K := raw Y) (p := p) (i := i+1) (j := j)
      (a.val - (extend Y (pull ((incl Y).f (i+1)) a)).val) := by
  choose b hb using h
  let L (r : Fin (i+1)) : Y _⦋i+1⦌ ⟶ Y _⦋i⦌ :=
    (P (X := Y) r.val).f (i+1) ≫ Y.δ r.rev.succ
  have eq : 𝟙 ((raw Y).X (i+1)) - (proj Y).f (i+1) ≫ (incl Y).f (i+1) =
      ∑ r : Fin (i+1) with r.val < i+1, L r ≫ Y.σ r.rev := by
    have g := congrArg (fun f : raw Y ⟶ raw Y => f.f (i+1))
      (PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap Y)
    change (proj Y).f (i+1) ≫ (incl Y).f (i+1) = (PInfty (X := Y)).f (i+1) at g
    rw [g]
    trans (QInfty (X := Y)).f (i+1)
    · exact sub_eq_of_eq_add' (PInfty_f_add_QInfty_f (X := Y) (i+1)).symm
    rw [QInfty_f,decomposition_Q]
    simp only [L,Category.assoc]
  let E := HomologicalComplex.eval (ModuleCat.{0} ℤ) (.down ℕ) j
  have g := congrArg E.map eq
  rw [Functor.map_sub,E.map_id,E.map_comp,Functor.map_sum] at g
  refine ⟨∑ r : Fin (i+1) with r.val < i+1, (L r).f (j-1) ≫ b r.rev,?_⟩
  change a.val - ((proj Y).f (i+1)).f j ≫ ((incl Y).f (i+1)).f j ≫ a.val = _
  rw [← Category.assoc]
  have g' := congrArg (fun f => f ≫ a.val) g
  rw [Preadditive.sub_comp,Category.id_comp,Preadditive.sum_comp] at g'
  refine g'.trans ?_
  rw [Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro r _
  change ((L r).f j ≫ (Y.σ r.rev).f j) ≫ a.val = _
  rw [Category.assoc,hb,← Category.assoc,HomologicalComplex.Hom.comm,Category.assoc]
  rfl

def Reduced (i : ℕ) : Z (raw Y) p i j → Prop := match i with
  | 0 => fun _ => True
  | i+1 => fun a => ∀ r : Fin (i+1), ∃ b : Co (raw Y) p i (j-1),
      (Y.σ r).f j ≫ a.val = (Y _⦋i⦌).d j (j-1) ≫ b

lemma reduced_extend (a : Z (norm Y) p i j) : Reduced Y i (extend Y a) := by
  cases i with
  | zero => trivial
  | succ i =>
    intro r
    exact ⟨0,by rw [extend_degenerate,comp_zero]⟩

lemma reduced_iff (a : Z (raw Y) p i j) (ha : Reduced Y i a) :
    ∃ b : Z (norm Y) p i j, Exact (K := raw Y) (p := p) (i := i) (j := j)
      (a.val - (extend Y b).val) := by
  refine ⟨pull ((incl Y).f i) a,?_⟩
  cases i with
  | succ i => exact extend_surj Y a ha
  | zero =>
    have g := congrArg (fun f : raw Y ⟶ raw Y => f.f 0)
      (PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap Y)
    change (proj Y).f 0 ≫ (incl Y).f 0 = 𝟙 ((raw Y).X 0) at g
    have e := congrArg (fun f : (raw Y).X 0 ⟶ (raw Y).X 0 => f.f j) g
    simp only [HomologicalComplex.comp_f,HomologicalComplex.id_f] at e
    refine ⟨0,?_⟩
    change a.val - ((proj Y).f 0).f j ≫ ((incl Y).f 0).f j ≫ a.val = _
    rw [← Category.assoc,e,Category.id_comp,sub_self,comp_zero]

structure RowCoordinates (p n j : ℕ) where
  read : ∀ i, Z (raw Y) p i j → Cobar.V p n i j
  onto : ∀ i v, ∃ a, Reduced Y i a ∧ read i a = v
  sub : ∀ i a b, read i (diff a b) = read i a - read i b
  kernel : ∀ i (a : Z (raw Y) p i j), Reduced Y i a → (read i a = 0 ↔
    Exact (K := raw Y) (p := p) (i := i) (j := j) a.val)
  faces : ∀ i (a : Z (raw Y) p i j), Reduced Y i a → read (i+1) (horiz a) = Cobar.δ p n i j (read i a)

lemma reduced_diff (a b : Z (raw Y) p i j) (ha : Reduced Y i a) (hb : Reduced Y i b) :
    Reduced Y i (diff a b) := by
  cases i with
  | zero => trivial
  | succ i =>
    intro r
    obtain ⟨u,hu⟩ := ha r
    obtain ⟨v,hv⟩ := hb r
    refine ⟨u-v,?_⟩
    change _ ≫ (a.val - b.val) = _
    rw [Preadditive.comp_sub,hu,hv,Preadditive.comp_sub]

def normalize (c : RowCoordinates Y p n j) : Coordinates (norm Y) p n j where
  read i a := c.read i (extend Y a)
  onto i v := by
    obtain ⟨a,ha,rfl⟩ := c.onto i v
    obtain ⟨b,hb⟩ := reduced_iff Y a ha
    have h := (c.kernel _ _ (reduced_diff Y a _ ha (reduced_extend Y b))).mpr hb
    rw [c.sub,sub_eq_zero] at h
    exact ⟨b,h.symm⟩
  sub i a b := by
    have e : extend Y (diff a b) = diff (extend Y a) (extend Y b) :=
      Subtype.ext (Preadditive.comp_sub _ _ _)
    rw [e,c.sub]
  kernel i a := (c.kernel _ _ (reduced_extend Y a)).trans (extend_exact Y a)
  faces i a := by rw [extend_horiz,c.faces _ _ (reduced_extend Y a)]

end Normalize
end Column

open KTheoryFoundations.TopologyModelSpec (BisimplicialSet)
theorem compare_of_coordinates {X : BisimplicialSet.{0}} {i k : ℕ}
    (hi : i < k+2) (c : Column.Coordinates (bic X) p n (k+1-i)) :
    ∃ f : Filtered X p (k+1) i → Cobar.Cycles p n i (k+1-i),
      ∀ x y, Cobar.Boundary ((f x).val - (f y).val) →
        ∃ z : Filtered X p (k+1) (i+1), ∃ t : (totalChains X).X k ⟶ ModuleCat.of ℤ (ZMod p),
          x.val.val - y.val.val = (totalChains X).d (k+1) k ≫ t + z.val.val :=
  Column.compare c (show i+(k+1-i)=k+1 by omega)

abbrev verticalRows (X : BisimplicialSet.{0}) : SimplicialObject Column.Ch :=
  ((SimplicialObject.whiskering _ _).obj (AlgebraicTopology.normalizedMooreComplex
    (ModuleCat.{0} ℤ))).obj
    (((KTheoryFoundations.SimplicialHomologySpec.linearizedBisimplicial ℤ).obj
      (ModuleCat.of ℤ ℤ)).obj X)

theorem compare_of_rows {X : BisimplicialSet.{0}} {i k : ℕ}
    (hi : i < k+2) (c : Column.RowCoordinates (verticalRows X) p n (k+1-i)) :
    ∃ f : Filtered X p (k+1) i → Cobar.Cycles p n i (k+1-i),
      ∀ x y, Cobar.Boundary ((f x).val - (f y).val) →
        ∃ z : Filtered X p (k+1) (i+1), ∃ t : (totalChains X).X k ⟶ ModuleCat.of ℤ (ZMod p),
          x.val.val - y.val.val = (totalChains X).d (k+1) k ≫ t + z.val.val :=
  compare_of_coordinates hi (Column.normalize (verticalRows X) c)

end IndexGeometry.TOP05.UniversalOddUpperBound
namespace IndexGeometry.TOP05.UniversalOddUpperBound.Bar
open CategoryTheory Opposite SimplexCategory KTheoryFoundations.GroupCompletionHomologySpec
open scoped Simplicial Classical
set_option backward.isDefEq.respectTransparency false
variable {n m : ℕ}

def cutIndex (a : Fin n) : Fin (n+2) := ⟨a.val+1,by omega⟩

def cut (a : Fin n) : CircleEdge ⦋n⦌ := by
  refine ⟨toMk₁ (cutIndex a),?_⟩
  intro y
  fin_cases y
  · exact ⟨0,toMk₁_of_castSucc_lt _ _ (by simp [cutIndex,Fin.lt_def])⟩
  · exact ⟨a.succ,toMk₁_of_le_castSucc _ _ (by simp [cutIndex,Fin.le_def])⟩

lemma cut_injective : Function.Injective (cut (n := n)) := by
  intro a b e
  have h := toMk₁_injective (show toMk₁ (cutIndex a) = toMk₁ (cutIndex b) from congrArg Subtype.val e)
  simpa [cutIndex,Fin.ext_iff] using h

lemma cut_surjective : Function.Surjective (cut (n := n)) := by
  rintro ⟨f,h⟩
  obtain ⟨t,rfl⟩ := toMk₁_surjective f
  obtain ⟨a,ha⟩ := h 0
  obtain ⟨b,hb⟩ := h 1
  have u := (toMk₁_apply_eq_zero_iff t a).mp ha
  have v := (toMk₁_apply_eq_one_iff t b).mp hb
  simp only [Fin.lt_def,Fin.le_def,Fin.val_castSucc] at u v
  refine ⟨⟨t.val-1,by omega⟩,Subtype.ext ?_⟩
  apply congrArg toMk₁
  apply Fin.ext
  simp only [cutIndex]
  omega

def labels (n : ℕ) : Fin n ≃ CircleEdge ⦋n⦌ :=
  Equiv.ofBijective cut ⟨cut_injective,cut_surjective⟩

lemma maps_cut (f : ⦋m⦌ ⟶ ⦋n⦌) (a : Fin n) (b : Fin m) :
    (opMap f.op).toFun (some (cut a)) = some (cut b) ↔
      f ≫ toMk₁ (cutIndex a) = toMk₁ (cutIndex b) := by
  change (if h : Function.Surjective (f ≫ (cut a).val).toOrderHom then
    some (⟨_,h⟩ : CircleEdge ⦋m⦌) else none) = some (cut b) ↔
    f ≫ (cut a).val = (cut b).val
  split
  · rw [Option.some.injEq,Subtype.ext_iff]
  · rename_i h
    exact iff_of_false (by simp) (fun e => h (e.symm ▸ (cut b).property))

lemma face_cut (r : Fin (n+2)) (a : Fin (n+1)) (b : Fin n) :
    (opMap (δ r).op).toFun (some (cut a)) = some (cut b) ↔
      (a.val < r.val ∧ a.val = b.val) ∨ (r.val ≤ a.val ∧ a.val = b.val+1) := by
  rw [maps_cut]
  rcases le_or_gt (cutIndex a) r.castSucc with h|h
  · rw [δ_comp_toMk₁_of_le _ _ h,toMk₁_injective.eq_iff,Fin.ext_iff]
    have hh : a.val+1 ≤ r.val := h
    simp only [cutIndex,Fin.coe_castPred]
    omega
  · rw [δ_comp_toMk₁_of_lt _ _ h,toMk₁_injective.eq_iff,Fin.ext_iff]
    have hh : r.val < a.val+1 := h
    simp only [cutIndex,Fin.val_pred]
    omega

lemma degeneracy_cut (r : Fin (n+1)) (a : Fin n) (b : Fin (n+1)) :
    (opMap (σ r).op).toFun (some (cut a)) = some (cut b) ↔
      (a.val < r.val ∧ a.val = b.val) ∨ (r.val ≤ a.val ∧ a.val+1 = b.val) := by
  rw [maps_cut]
  rcases le_or_gt (cutIndex a) r.castSucc with h|h
  · rw [σ_comp_toMk₁_of_le _ _ h,toMk₁_injective.eq_iff,Fin.ext_iff]
    simp only [cutIndex,Fin.le_def,Fin.val_castSucc] at *
    omega
  · rw [σ_comp_toMk₁_of_lt _ _ h,toMk₁_injective.eq_iff,Fin.ext_iff]
    simp only [cutIndex,Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at *
    omega


variable (D : Simp) (l : SimplexCategory)
def tuple (n : ℕ) (l : SimplexCategory) :
    (rows D).obj (op ⦋n⦌,op l) ≃ (Fin n → D.obj (op l)) :=
  (edges D ⦋n⦌ l).trans (Equiv.arrowCongr (labels n).symm (Equiv.refl _))

lemma tuple_vertical (t : SimplexCategory) (f : t ⟶ l)
    (x : (rows D).obj (op ⦋n⦌,op l)) (a : Fin n) :
    tuple D n t ((rows D).map (𝟙 (op ⦋n⦌), f.op) x) a =
      D.map f.op (tuple D n l x a) :=
  edge_vertical D ⦋n⦌ t l f x (cut a)

local instance (s : SimplexCategory) : Fintype (CircleEdge s) := Fintype.ofFinite _
lemma tuple_map (f : ⦋m⦌ ⟶ ⦋n⦌)
    (x : (rows D).obj (op ⦋n⦌,op l)) (b : Fin m) :
    tuple D m l ((rows D).map (f.op,𝟙 (op l)) x) b =
      ∑ a : Fin n, if (opMap f.op).toFun (some (cut a)) = some (cut b)
        then tuple D n l x a else 0 := by
  refine (horizontal D l f x (cut b)).trans ?_
  exact (Equiv.sum_comp (labels n) (fun a =>
    if (opMap f.op).toFun (some a) = some (cut b) then edges D ⦋n⦌ l x a else 0)).symm

lemma tuple_face (r : Fin (n+2)) (x : (rows D).obj (op ⦋n+1⦌,op l)) (b : Fin n) :
    tuple D n l ((rows D).map ((δ r).op,𝟙 (op l)) x) b =
      (if b.val < r.val then tuple D (n+1) l x b.castSucc else 0) +
      (if r.val ≤ b.val+1 then tuple D (n+1) l x b.succ else 0) := by
  rw [tuple_map]
  let v := tuple D (n+1) l x
  trans ∑ a : Fin (n+1),
    ((if a = b.castSucc then (if b.val < r.val then v b.castSucc else 0) else 0) +
     (if a = b.succ then (if r.val ≤ b.val+1 then v b.succ else 0) else 0))
  · apply Finset.sum_congr rfl
    intro a _
    have h := face_cut r a b
    change (if _ then v a else 0) = _
    by_cases h₁ : a = b.castSucc
    · subst a
      rw [ite_eq_left rfl,ite_eq_right (show b.castSucc ≠ b.succ by simp [Fin.ext_iff]),add_zero]
      exact if_congr (h.trans (by simp)) rfl rfl
    by_cases h₂ : a = b.succ
    · subst a
      rw [ite_eq_right h₁,ite_eq_left rfl,zero_add]
      exact if_congr (h.trans (by simp)) rfl rfl
    rw [ite_eq_right h₁,ite_eq_right h₂,add_zero,ite_eq_right (h.not.mpr (by simp only [Fin.ext_iff,Fin.val_succ,Fin.val_castSucc] at h₁ h₂; omega))]
  · rw [Finset.sum_add_distrib]
    simp [v]

lemma tuple_insert_zero (r : Fin (n+1)) (x : (rows D).obj (op ⦋n⦌,op l)) :
    tuple D (n+1) l ((rows D).map ((σ r).op,𝟙 (op l)) x) r = 0 := by
  rw [tuple_map]
  apply Finset.sum_eq_zero
  intro a _
  rw [ite_eq_right]
  rw [degeneracy_cut]
  omega

lemma tuple_insert_other (r : Fin (n+1)) (x : (rows D).obj (op ⦋n⦌,op l)) (b : Fin n) :
    tuple D (n+1) l ((rows D).map ((σ r).op,𝟙 (op l)) x) (r.succAbove b) =
      tuple D n l x b := by
  rw [tuple_map,Finset.sum_eq_single b]
  · rw [ite_eq_left]
    rw [degeneracy_cut]
    unfold Fin.succAbove
    split <;> simp_all [Fin.lt_def]
  · intro a _ ha
    apply ite_eq_right
    rw [degeneracy_cut]
    unfold Fin.succAbove
    split <;> simp_all [Fin.lt_def,Fin.ext_iff] <;> omega
  · simp

abbrev row (D : Simp) (n : ℕ) : SSet.{0} :=
  (Functor.curry.obj (rows D)).obj (op ⦋n⦌)

abbrev restrictRow (D : Simp) (f : ⦋m⦌ ⟶ ⦋n⦌) : row D n ⟶ row D m :=
  (Functor.curry.obj (rows D)).map f.op

def coordinate (a : Fin n) : row D n ⟶ underlying D where
  app i := ↾fun x => tuple D n i.unop x a
  naturality i j f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact tuple_vertical D i.unop j.unop f.unop x a

lemma face_coordinate (r : Fin (n+2)) (b : Fin n) (i : SimplexCategoryᵒᵖ)
    (x : (row D (n+1)).obj i) :
    (show D.obj i from (coordinate D b).app i
      ((restrictRow D (δ r)).app i x)) =
      (if b.val < r.val then (show D.obj i from (coordinate D b.castSucc).app i x)
        else 0) +
      (if r.val ≤ b.val+1 then (show D.obj i from (coordinate D b.succ).app i x)
        else 0) :=
  tuple_face D i.unop r x b

lemma inner_sum (b : Fin n) (i : SimplexCategoryᵒᵖ)
    (x : (row D (n+1)).obj i) :
    (show D.obj i from (coordinate D b).app i
      ((restrictRow D (δ b.castSucc.succ)).app i x)) =
      (show D.obj i from (coordinate D b.castSucc).app i x) +
      (show D.obj i from (coordinate D b.succ).app i x) := by
  rw [face_coordinate,ite_eq_left (by simp),ite_eq_left (by simp)]

open LinearizeSpec (SumAt S)
open Linearize.Real (chart_surj chart_map)
variable {p q : ℕ} (M : Model (ZMod p) q)

def realizeCoordinate (b : Fin n) (x : SSet.toTop.obj (row M.D n)) :=
  M.h (SSet.toTop.map (coordinate M.D b) x)

lemma realize_inner_sum (b : Fin n) (x : SSet.toTop.obj (row M.D (n+1))) :
    realizeCoordinate M b (SSet.toTop.map (restrictRow M.D (δ b.castSucc.succ)) x) =
      (show SumAt (ZMod p) (S q).point from realizeCoordinate M b.castSucc x) +
      (show SumAt (ZMod p) (S q).point from realizeCoordinate M b.succ x) := by
  obtain ⟨i,u,t,rfl⟩ := chart_surj _ x
  unfold realizeCoordinate
  rw [chart_map,chart_map,chart_map,chart_map]
  exact (congrArg (fun v : M.D.obj i => M.h (LinearizeSpec.atSimplex (underlying M.D) i v t))
    (inner_sum M.D b i u)).trans (M.add i _ _ t)


open JointGeometry.Spectra.Specs
open EMRepresentSpec (K)
def rowSpace (D : Simp) (n : ℕ) : BasedCW.{0} :=
  JointGeometry.EMSpaces.basedRealization (X := row D n) ((tuple D n ⦋0⦌).symm 0)

def realizeMap (f : row M.D n ⟶ underlying M.D) :
    BasedMap (rowSpace M.D n).toBasedSpace (K (ZMod p) q) where
  hom := ⟨fun x => M.h (SSet.toTop.map f x),M.h.continuous.comp (SSet.toTop.map f).hom.continuous⟩
  point_eq := by
    let v := (tuple M.D n ⦋0⦌).symm 0
    have e : (rowSpace M.D n).point =
        LinearizeSpec.atSimplex (row M.D n) (op ⦋0⦌) v Classical.ofNonempty := by
      change LinearizeSpec.atSimplex (row M.D n) (op ⦋0⦌) v _ = _
      exact congrArg (LinearizeSpec.atSimplex (row M.D n) (op ⦋0⦌) v) (Subsingleton.elim _ _)
    change M.h (SSet.toTop.map f (rowSpace M.D n).point) = _
    rw [e,chart_map]
    have h : f.app (op ⦋0⦌) v = (0 : M.D.obj (op ⦋0⦌)) := M.sub.elim _ _
    rw [h]
    exact M.zero _ _

lemma row_cells (D : Simp) (n : ℕ) :
    Nonempty (Spaces.basedCells (rowSpace D n).toBasedSpace) := by
  let U := rowSpace D n
  let := U.hausdorff
  exact EMLetters.cells_of_vertex U.toBasedSpace ⟨U.cells,U.pointCell⟩

open UniversalHomologySpec EMRepresentSpec OddPowerSpec SmashSpec ProductSpec
variable {P : Powers.{0} p} {B : Beta.{0} p}

theorem inner_primitive (ι : Family.{0}) (hr : Represents ι)
    (hp : p ≠ 2) (hP : Laws P) (hB : IsBeta B) (b : Fin n) (w : Word) :
    PrimitiveOn
      (pointed (realizeMap M (coordinate M.D b.castSucc)))
      (pointed (realizeMap M (coordinate M.D b.succ)))
      (pointed (realizeMap M (restrictRow M.D (δ b.castSucc.succ) ≫ coordinate M.D b)))
      (act (powers P B q hp) (ι (ZMod p) q) w) := by
  apply primitive_universal ι hr hp hP hB (row_cells M.D (n+1))
  intro x
  change M.h (SSet.toTop.map (_ ≫ _) x) = _
  rw [SSet.toTop.map_comp]
  exact realize_inner_sum M b x

end IndexGeometry.TOP05.UniversalOddUpperBound.Bar
namespace IndexGeometry.TOP05.UniversalOddUpperBound
open CategoryTheory
open KTheoryFoundations.TopologyModelSpec (BisimplicialSet)
variable {p n : ℕ}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
section TopColumn
open CategoryTheory.Limits AlgebraicTopology Opposite KTheoryFoundations.SimplicialHomologySpec
open scoped Simplicial
variable {k : ℕ}

lemma norm_zero_map {T : SimplicialObject (ModuleCat.{0} ℤ)} (f : T ⟶ T)
    (h : f.app (op ⦋0⦌) = 𝟙 _) :
    ((normalizedMooreComplex _).map f).f 0 = 𝟙 _ := by
  have e := (inclusionOfMooreComplex _).naturality f
  have g := congrArg (fun z => HomologicalComplex.Hom.f z 0) e
  simp only [HomologicalComplex.comp_f] at g
  change _ ≫ (NormalizedMooreComplex.objX T 0).arrow =
    (NormalizedMooreComplex.objX T 0).arrow ≫ f.app (op ⦋0⦌) at g
  rw [h,Category.comp_id] at g
  exact (cancel_mono (NormalizedMooreComplex.objX T 0).arrow).mp (g.trans (Category.id_comp _).symm)

lemma vertical_zero_map (X : BisimplicialSet.{0}) (r : ℕ)
    (h : Subsingleton (X.obj (op ⦋r⦌,op ⦋0⦌))) (f : op ⦋r⦌ ⟶ op ⦋r⦌) :
    ((verticalRows X).map f).f 0 = 𝟙 _ := by
  let L := ((linearizedBisimplicial ℤ).obj (ModuleCat.of ℤ ℤ)).obj X
  apply norm_zero_map (L.map f)
  let F := (coefficientChains ℤ).obj (ModuleCat.of ℤ ℤ)
  have e : X.map (f,𝟙 (op ⦋0⦌)) = 𝟙 (X.obj (op ⦋r⦌,op ⦋0⦌)) := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Subsingleton.elim _ _
  change F.map (X.map ((f,𝟙 (op ⦋0⦌)) : (op ⦋r⦌,op ⦋0⦌) ⟶ (op ⦋r⦌,op ⦋0⦌))) = 𝟙 _
  rw [e,F.map_id]

lemma top_vanish (X : BisimplicialSet.{0})
    (h : Subsingleton (X.obj (op ⦋k+1⦌,op ⦋0⦌)))
    (a : Column.Z (bic X) p (k+1) 0) : a.val = 0 := by
  let Y := verticalRows X
  have hg := Column.extend_degenerate Y a 0
  have e : (Y.δ (0 : Fin (k+2))).f 0 ≫ (Y.σ (0 : Fin (k+1))).f 0 = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f]
    unfold SimplicialObject.δ SimplicialObject.σ
    rw [← Y.map_comp]
    exact vertical_zero_map X _ h _
  have z : (Column.extend Y a).val = 0 := by
    change _ ≫ _ = 𝟙 (((Column.raw Y).X (k+1)).X 0) at e
    rw [← Category.id_comp (Column.extend Y a).val,← e,Category.assoc,hg,comp_zero]
  have he := (Column.extend_exact Y a).mp ⟨0,by rw [z,comp_zero]⟩
  obtain ⟨b,hb⟩ := he
  rw [hb,HomologicalComplex.shape _ _ _ (by decide : ¬ (ComplexShape.down ℕ).Rel 0 0),zero_comp]


theorem compare_top (M : Bar.Model (ZMod p) n) (k : ℕ) :
    let X := Bar.rows M.D
    ∃ f : Filtered X p (k+1) (k+1) → Cobar.Cycles p n (k+1) (k+1-(k+1)),
      ∀ x y, Cobar.Boundary ((f x).val - (f y).val) →
        ∃ z : Filtered X p (k+1) (k+1+1), ∃ t : (totalChains X).X k ⟶ ModuleCat.of ℤ (ZMod p),
          x.val.val - y.val.val = (totalChains X).d (k+1) k ≫ t + z.val.val := by
  intro X
  have h : Subsingleton (X.obj (op ⦋k+1⦌,op ⦋0⦌)) := by
    let := M.sub
    exact (Bar.edges M.D ⦋k+1⦌ ⦋0⦌).injective.subsingleton
  have vanish (x : Filtered X p (k+1) (k+1)) : x.val.val = 0 := by
    apply HomologicalComplex₂.total.hom_ext (K := bic X) (c₁₂ := .down ℕ)
    intro r s e
    rw [comp_zero]
    change r+s=k+1 at e
    by_cases hr : r < k+1
    · exact x.property r s e hr
    have : s = 0 := by omega
    subst s
    have : r = k+1 := by omega
    subst r
    exact top_vanish X h (Column.leading (K := bic X) (p := p) (i := k+1)
      (d := k+1) x (show k+1+0=k+1 from rfl))
  refine ⟨fun _ => 0,fun x y _ => ⟨⟨x.val,?_⟩,0,?_⟩⟩
  · intro r s e hr
    rw [vanish,comp_zero]
  · change x.val.val - y.val.val = _ + x.val.val
    rw [vanish y,sub_zero,comp_zero,zero_add]

lemma norm_vanish (Y : SimplicialObject (ModuleCat.{0} ℤ))
    (h : Y.δ (0 : Fin (k+2)) ≫ Y.σ (0 : Fin (k+1)) = 𝟙 _) :
    𝟙 (((normalizedMooreComplex _).obj Y).X (k+1)) = 0 := by
  have e := DoldKan.σ_comp_PInfty Y (0 : Fin (k+1))
  have g : (DoldKan.PInfty (X := Y)).f (k+1) = 0 := by
    have g := congrArg (fun f => Y.δ (0 : Fin (k+2)) ≫ f) e
    rw [← Category.assoc,h,Category.id_comp,comp_zero] at g
    exact g
  have b := congrArg (fun f => HomologicalComplex.Hom.f f (k+1))
    (DoldKan.inclusionOfMooreComplexMap_comp_PInfty Y)
  simp only [HomologicalComplex.comp_f,g,comp_zero] at b
  have u := congrArg (fun f => HomologicalComplex.Hom.f f (k+1))
    (DoldKan.splitMonoInclusionOfMooreComplexMap Y).id
  simp only [HomologicalComplex.comp_f,HomologicalComplex.id_f,← b,zero_comp] at u
  exact u.symm

lemma bottom_vanish (X : BisimplicialSet.{0})
    (h : Subsingleton (X.obj (op ⦋0⦌,op ⦋k+1⦌)))
    (a : Column.Z (bic X) p 0 (k+1)) : a.val = 0 := by
  let Y := verticalRows X
  let L := (((linearizedBisimplicial ℤ).obj (ModuleCat.of ℤ ℤ)).obj X).obj (op ⦋0⦌)
  have g : L.δ (0 : Fin (k+2)) ≫ L.σ (0 : Fin (k+1)) = 𝟙 _ := by
    unfold SimplicialObject.δ SimplicialObject.σ
    rw [← L.map_comp]
    let F := (coefficientChains ℤ).obj (ModuleCat.of ℤ ℤ)
    let f := (SimplexCategory.δ (0 : Fin (k+2))).op ≫ (SimplexCategory.σ (0 : Fin (k+1))).op
    have e : X.map (𝟙 (op ⦋0⦌),f) = 𝟙 (X.obj (op ⦋0⦌,op ⦋k+1⦌)) := by
      apply ConcreteCategory.hom_ext
      intro x
      exact Subsingleton.elim _ _
    change F.map (X.map ((𝟙 (op ⦋0⦌),f) :
      (op ⦋0⦌,op ⦋k+1⦌) ⟶ (op ⦋0⦌,op ⦋k+1⦌))) = 𝟙 _
    rw [e,F.map_id]
  have z : 𝟙 (((Column.raw Y).X 0).X (k+1)) = 0 := norm_vanish L g
  have u := congrArg (fun f : Column.norm Y ⟶ Column.norm Y => (f.f 0).f (k+1))
    (DoldKan.splitMonoInclusionOfMooreComplexMap Y).id
  simp only [HomologicalComplex.comp_f,HomologicalComplex.id_f] at u
  have he : (Column.extend Y a).val = 0 := by
    rw [← Category.id_comp (Column.extend Y a).val,z,zero_comp]
  have v := congrArg (fun f => ((Column.incl Y).f 0).f (k+1) ≫ f) he
  change _ ≫ ((Column.proj Y).f 0).f (k+1) ≫ a.val = _ at v
  change ((Column.incl Y).f 0).f (k+1) ≫ ((Column.proj Y).f 0).f (k+1) = 𝟙 (((bic X).X 0).X (k+1)) at u
  rw [← Category.assoc,u,comp_zero] at v
  exact (Category.id_comp a.val).symm.trans v

theorem compare_bottom (M : Bar.Model (ZMod p) n) (k : ℕ) :
    let X := Bar.rows M.D
    ∃ f : Filtered X p (k+1) 0 → Cobar.Cycles p n 0 (k+1-0),
      ∀ x y, Cobar.Boundary ((f x).val - (f y).val) →
        ∃ z : Filtered X p (k+1) 1, ∃ t : (totalChains X).X k ⟶ ModuleCat.of ℤ (ZMod p),
          x.val.val - y.val.val = (totalChains X).d (k+1) k ≫ t + z.val.val := by
  intro X
  have h : Subsingleton (X.obj (op ⦋0⦌,op ⦋k+1⦌)) := by
    let e := Bar.edges M.D ⦋0⦌ ⦋k+1⦌
    have : IsEmpty (KTheoryFoundations.GroupCompletionHomologySpec.CircleEdge ⦋0⦌) := by
      constructor
      intro a
      obtain ⟨u,hu⟩ := a.property 0
      obtain ⟨v,hv⟩ := a.property 1
      have eq : u = v := @Subsingleton.elim (Fin 1) inferInstance u v
      subst v
      exact zero_ne_one (hu.symm.trans hv)
    exact e.injective.subsingleton
  have van (x : Filtered X p (k+1) 0) :=
    bottom_vanish X h (Column.leading (K := bic X) (p := p) (i := 0) (d := k+1)
      x (show 0+(k+1)=k+1 by omega))
  let z (x y : Filtered X p (k+1) 0) : Cocycles (totalChains X) (k+1) (ZMod p) :=
    ⟨x.val.val - y.val.val,by rw [Preadditive.comp_sub,x.val.property,y.val.property,sub_zero]⟩
  refine ⟨fun _ => 0,fun x y _ => ⟨⟨z x y,?_⟩,0,?_⟩⟩
  · intro r s e hr
    have : r = 0 := by omega
    subst r
    have : s = k+1 := by omega
    subst s
    change _ ≫ (x.val.val - y.val.val) = _
    rw [Preadditive.comp_sub]
    exact (congrArg₂ (· - ·) (van x) (van y)).trans (sub_zero _)
  · rw [comp_zero,zero_add]

theorem compare_positive_rows (M : Bar.Model (ZMod p) n)
    (rows : ∀ j : ℕ, 0 < j →
      Nonempty (Column.RowCoordinates (verticalRows (Bar.rows M.D)) p n j))
    (k i : ℕ) (hi : i < k+2) :
    let X := Bar.rows M.D
    ∃ f : Filtered X p (k+1) i → Cobar.Cycles p n i (k+1-i),
      ∀ x y, Cobar.Boundary ((f x).val - (f y).val) →
        ∃ z : Filtered X p (k+1) (i+1), ∃ t : (totalChains X).X k ⟶ ModuleCat.of ℤ (ZMod p),
          x.val.val - y.val.val = (totalChains X).d (k+1) k ≫ t + z.val.val := by
  by_cases h : i = 0
  · subst i
    exact compare_bottom M k
  by_cases h' : i = k+1
  · subst i
    exact compare_top M k
  obtain ⟨c⟩ := rows (k+1-i) (by omega)
  exact compare_of_rows hi c

end TopColumn
end IndexGeometry.TOP05.UniversalOddUpperBound
namespace IndexGeometry.TOP05.UniversalOddUpperBound.Bar
open CategoryTheory AlgebraicTopology Opposite KTheoryFoundations.SimplicialHomologySpec
open scoped Simplicial
variable {p i j : ℕ}
set_option backward.isDefEq.respectTransparency false

abbrev chains (D : Simp) (r : ℕ) :=
  ((normalizedChains ℤ).obj (ModuleCat.of ℤ ℤ)).obj (row D r)

abbrev chainMap (D : Simp) {r s : ℕ} (f : ⦋s⦌ ⟶ ⦋r⦌) : chains D r ⟶ chains D s :=
  ((normalizedChains ℤ).obj (ModuleCat.of ℤ ℤ)).map (restrictRow D f)

lemma horizontal_sum (D : Simp)
    (a : Column.Z (Column.raw (verticalRows (rows D))) p i j) :
    (Column.horiz a).val = ∑ r : Fin (i+2),
      (-1 : ℤ)^r.val • ((chainMap D (SimplexCategory.δ r)).f j ≫ a.val) := by
  let Y := verticalRows (rows D)
  let E := HomologicalComplex.eval (ModuleCat.{0} ℤ) (.down ℕ) j
  change E.map (((alternatingFaceMapComplex _).obj Y).d (i+1) i) ≫ a.val = _
  rw [alternatingFaceMapComplex_obj_d,AlternatingFaceMapComplex.objD,
      E.map_sum,Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro r _
  rw [E.map_zsmul,Preadditive.zsmul_comp]
  rfl

lemma reduced_iff_insertions (D : Simp)
    (a : Column.Z (Column.raw (verticalRows (rows D))) p (i+1) j) :
    Column.Reduced (verticalRows (rows D)) (i+1) a ↔
      ∀ r : Fin (i+1), ∃ b : (chains D i).X (j-1) ⟶ ModuleCat.of ℤ (ZMod p),
        (chainMap D (SimplexCategory.σ r)).f j ≫ a.val = (chains D i).d j (j-1) ≫ b :=
  Iff.rfl

end IndexGeometry.TOP05.UniversalOddUpperBound.Bar

namespace IndexGeometry.TOP05.UniversalOddUpperBound.Vertical
open CategoryTheory CategoryTheory.Limits HomologicalComplex EMRepresent.MooreClassification
open JointGeometry.Spectra.Specs EMRepresentSpec ProductSpec SmashSpec
open EMRealization (Sing)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

abbrev Complex := ChainComplex (ModuleCat.{0} ℤ) ℕ
variable {C D : Complex} {k p : ℕ}

def closed (C : Complex) (p k : ℕ) : AddSubgroup (C.X (k+1) ⟶ ModuleCat.of ℤ (ZMod p)) where
  carrier := {a | C.d (k+2) (k+1) ≫ a = 0}
  zero_mem' := comp_zero
  add_mem' {a b} ha hb := by
    change C.d (k+2) (k+1) ≫ (a+b) = 0
    rw [Preadditive.comp_add,show C.d (k+2) (k+1) ≫ a = 0 from ha,
      show C.d (k+2) (k+1) ≫ b = 0 from hb,add_zero]
  neg_mem' {a} ha := by
    change C.d (k+2) (k+1) ≫ (-a) = 0
    rw [Preadditive.comp_neg,show C.d (k+2) (k+1) ≫ a = 0 from ha,neg_zero]

def pre (f : C ⟶ D) : closed D p k →+ closed C p k where
  toFun a := ⟨f.f (k+1) ≫ a.val, by
    change C.d (k+2) (k+1) ≫ _ = 0
    rw [← Category.assoc,← Hom.comm,Category.assoc,
      show D.d (k+2) (k+1) ≫ a.val = 0 from a.property,comp_zero]⟩
  map_zero' := Subtype.ext comp_zero
  map_add' _ _ := Subtype.ext (Preadditive.comp_add _ _ _ _ _ _)

def Rel (a b : closed C p k) : Prop :=
  ∃ t : C.X k ⟶ ModuleCat.of ℤ (ZMod p), a.val = C.d (k+1) k ≫ t + b.val

lemma Rel.symm {a b : closed C p k} (h : Rel a b) : Rel b a := by
  obtain ⟨t,ht⟩ := h
  exact ⟨-t,by rw [Preadditive.comp_neg,ht,neg_add_cancel_left]⟩

lemma Rel.trans {a b c : closed C p k} (h : Rel a b) (g : Rel b c) : Rel a c := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨s,hs⟩ := g
  exact ⟨t+s,by rw [Preadditive.comp_add,ht,hs,add_assoc]⟩

lemma Rel.pull {a b : closed D p k} (h : Rel a b) (f : C ⟶ D) :
    Rel (pre f a) (pre f b) := by
  obtain ⟨t,ht⟩ := h
  refine ⟨f.f k ≫ t,?_⟩
  change f.f (k+1) ≫ a.val = _ + (f.f (k+1) ≫ b.val)
  rw [ht,Preadditive.comp_add,← Category.assoc,Hom.comm,Category.assoc]

lemma retract {f : C ⟶ D} {g : D ⟶ C} (h : Homotopy (f ≫ g) (𝟙 C))
    (a : closed C p k) : Rel (pre f (pre g a)) a := by
  refine ⟨h.hom k (k+1) ≫ a.val,?_⟩
  have e := h.comm (k+1)
  rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex] at e
  have u := congrArg (· ≫ a.val) e
  have ha : C.d (k+2) (k+1) ≫ a.val = 0 := a.property
  simp only [comp_f,Preadditive.add_comp,Category.assoc,ha,comp_zero,add_zero,
    id_f,Category.id_comp] at u
  exact u

abbrev unitMap (T : SSet.{0}) := MC.map (sSetTopAdj.unit.app T)

abbrev singReal (T : SSet.{0}) := TopCat.toSSet.obj (SSet.toTop.obj T)

lemma inverse_exists (T : SSet.{0}) :
    ∃ g : MC.obj (singReal T) ⟶ MC.obj T,
      Nonempty (Homotopy (unitMap T ≫ g) (𝟙 _)) ∧
      Nonempty (Homotopy (g ≫ unitMap T) (𝟙 _)) := by
  have src := mooreProjective ((𝟭 SSet).obj T)
  have tgt := mooreProjective ((SSet.toTop ⋙ TopCat.toSSet).obj T)
  obtain ⟨e,he⟩ := (ChainComplex.quasiIso_iff_of_projective (unitMap T)).mp
    (KTheoryFoundations.SimplicialHomology.quasiIso_unit_integral T)
  exact ⟨e.inv,by rw [← he]; exact ⟨e.homotopyHomInvId⟩,
    by rw [← he]; exact ⟨e.homotopyInvHomId⟩⟩

def back (T : SSet.{0}) := (inverse_exists T).choose

lemma forward {T : SSet.{0}} (a : closed (MC.obj T) p k) :
    Rel (pre (unitMap T) (pre (back T) a)) a :=
  retract (inverse_exists T).choose_spec.1.some a

lemma backward {T : SSet.{0}} (a : closed (MC.obj (singReal T)) p k) :
    Rel (pre (back T) (pre (unitMap T) a)) a :=
  retract (inverse_exists T).choose_spec.2.some a

def singular (X : BasedSpace.{0}) : closed (MC.obj (Sing X)) p k →+ H X (ZMod p) (k+1) :=
  AddMonoidHom.mk' (fun a => ordinaryClass (X := X) (A := ZMod p) (k := k) a) (by
    intro a b
    let u := representative (X := X) (A := ZMod p) (k := k) a
    let v := representative (X := X) (A := ZMod p) (k := k) b
    have e : normalize (u+v) = (show MooreCocycle (Sing X) (k+1) (ZMod p) from (a+b :
        closed (MC.obj (Sing X)) p k)) := by
      apply Subtype.ext
      have hu := normalize_rep (X := X) (A := ZMod p) (k := k) a
      have hv := normalize_rep (X := X) (A := ZMod p) (k := k) b
      change _ = a.val + b.val
      refine Eq.trans ?_ (congrArg₂ (· + ·) (congrArg Subtype.val hu) (congrArg Subtype.val hv))
      dsimp only [EMRepresent.MooreClassification.normalize]
      rw [map_add]
      rfl
    refine (congrArg (ordinaryClass (X := X) (A := ZMod p) (k := k)) e.symm).trans ?_
    rw [ordinary_normalize,map_add]
    rfl)

lemma singular_eq (X : BasedSpace.{0}) (a b : closed (MC.obj (Sing X)) p k) :
    singular X a = singular X b ↔ Rel a b :=
  ordinary_eq (X := X) (A := ZMod p) (k := k) a b

open Bar
def rowH (D : Simp) (i : ℕ) : closed (chains D i) p k →+
    H (rowSpace D i).toBasedSpace (ZMod p) (k+1) :=
  (singular (rowSpace D i).toBasedSpace).comp (pre (back (row D i)))

lemma rowH_eq (D : Simp) (i : ℕ) (a b : closed (chains D i) p k) :
    rowH D i a = rowH D i b ↔ Rel a b := by
  change singular (rowSpace D i).toBasedSpace (pre (back (row D i)) a) =
    singular (rowSpace D i).toBasedSpace (pre (back (row D i)) b) ↔ _
  rw [singular_eq]
  exact ⟨fun h => (forward a).symm.trans ((h.pull (unitMap (row D i))).trans (forward b)),
    fun h => h.pull _⟩

lemma rowH_onto (D : Simp) (i : ℕ) : Function.Surjective (rowH (p := p) (k := k) D i) := by
  intro x
  obtain ⟨a,rfl⟩ := ordinary_surjective (rowSpace D i).toBasedSpace (ZMod p) k x
  exact ⟨pre (unitMap (row D i)) a, (singular_eq (rowSpace D i).toBasedSpace _ a).mpr
    (backward (T := row D i) a)⟩

lemma reflect {T : SSet.{0}} {a b : closed (MC.obj (singReal T)) p k}
    (h : Rel (pre (unitMap T) a) (pre (unitMap T) b)) : Rel a b :=
  (backward a).symm.trans ((h.pull (back T)).trans (backward b))

lemma natural_back {T U : SSet.{0}} (f : T ⟶ U) (a : closed (MC.obj U) p k) :
    Rel (pre (back T) (pre (MC.map f) a))
      (pre (MC.map (TopCat.toSSet.map (SSet.toTop.map f))) (pre (back U) a)) := by
  apply reflect
  refine (forward (pre (MC.map f) a)).trans ?_
  have e : unitMap T ≫ MC.map (TopCat.toSSet.map (SSet.toTop.map f)) =
      MC.map f ≫ unitMap U := by
    unfold unitMap
    rw [← MC.map_comp,← MC.map_comp]
    exact congrArg MC.map (sSetTopAdj.unit.naturality f).symm
  have he : ∀ z : closed (MC.obj (singReal U)) p k,
      pre (unitMap T) (pre (MC.map (TopCat.toSSet.map (SSet.toTop.map f))) z) =
        pre (MC.map f) (pre (unitMap U) z) := by
    intro z
    apply Subtype.ext
    have h := congrArg (fun g => g.f (k+1) ≫ z.val) e
    simp only [comp_f,Category.assoc] at h
    exact h
  rw [he]
  exact (forward a).symm.pull _

open Opposite
open Linearize.Real (chart_map)
open scoped Simplicial
variable {n i j : ℕ} (M : Model (ZMod p) n)

def rowMap (f : ⦋j⦌ ⟶ ⦋i⦌) :
    BasedMap (rowSpace M.D i).toBasedSpace (rowSpace M.D j).toBasedSpace where
  hom := (SSet.toTop.map (restrictRow M.D f)).hom
  point_eq := by
    let := M.sub
    have h : Subsingleton ((row M.D j).obj (op ⦋0⦌)) :=
      (tuple M.D j ⦋0⦌).injective.subsingleton
    change SSet.toTop.map (restrictRow M.D f)
      (LinearizeSpec.atSimplex (row M.D i) (op ⦋0⦌) _ _) =
      LinearizeSpec.atSimplex (row M.D j) (op ⦋0⦌) _ _
    rw [chart_map, h.elim ((restrictRow M.D f).app _ _) ((tuple M.D j ⦋0⦌).symm 0)]

lemma rowH_natural (f : ⦋j⦌ ⟶ ⦋i⦌) (a : closed (chains M.D j) p k) :
    rowH M.D i (pre (chainMap M.D f) a) =
      pullH (rowMap M f) (ZMod p) (k+1) (rowH M.D j a) := by
  refine Eq.trans ((singular_eq (rowSpace M.D i).toBasedSpace _ _).mpr
    (natural_back (restrictRow M.D f) a)) ?_
  exact ordinary_natural (rowMap M f) (A := ZMod p) (k := k)
    (pre (back (row M.D j)) a) _ rfl

abbrev CohRow (i k : ℕ) := H (rowSpace M.D i).toBasedSpace (ZMod p) (k+1)
abbrev Y := verticalRows (rows M.D)
abbrev Raw (i k : ℕ) := Column.Z (Column.raw (Y M)) p i (k+1)
abbrev Normal (i k : ℕ) := Column.Z (Column.norm (Y M)) p i (k+1)

def ReducedH (i : ℕ) : CohRow M i k → Prop := match i with
  | 0 => fun _ => True
  | i+1 => fun a => ∀ r : Fin (i+1), pullH (rowMap M (SimplexCategory.σ r)) (ZMod p) (k+1) a = 0

def facesH (i : ℕ) (a : CohRow M i k) : CohRow M (i+1) k :=
  ∑ r : Fin (i+2), (-1 : ℤ)^r.val •
    pullH (rowMap M (SimplexCategory.δ r)) (ZMod p) (k+1) a

def cls (a : Raw M i k) : CohRow M i k := rowH (p := p) (k := k) M.D i a

lemma rowH_zero (a : closed (chains M.D i) p k) :
    rowH M.D i a = 0 ↔ ∃ b : (chains M.D i).X k ⟶ ModuleCat.of ℤ (ZMod p),
      a.val = (chains M.D i).d (k+1) k ≫ b := by
  rw [← map_zero (rowH (p := p) (k := k) M.D i),rowH_eq]
  unfold Rel
  simp only [AddSubgroup.coe_zero,add_zero]

lemma cls_reduced (a : Raw M i k) :
    Column.Reduced (Y M) i a ↔ ReducedH M i (cls M a) := by
  cases i with
  | zero => exact Iff.rfl
  | succ i =>
    rw [reduced_iff_insertions,ReducedH]
    apply forall_congr'
    intro r
    unfold cls
    rw [← rowH_natural,rowH_zero]
    exact Iff.rfl

lemma cls_faces (a : Raw M i k) : cls M (Column.horiz a) = facesH M i (cls M a) := by
  have e : (show closed (chains M.D (i+1)) p k from Column.horiz a) =
      ∑ r : Fin (i+2), (-1 : ℤ)^r.val •
        pre (chainMap M.D (SimplexCategory.δ r)) (show closed (chains M.D i) p k from a) := by
    apply Subtype.ext
    let G := closed (chains M.D (i+1)) p k
    refine (horizontal_sum M.D a).trans ?_
    change _ = G.subtype _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [map_zsmul]
    rfl
  unfold cls facesH
  refine (congrArg (rowH (p := p) (k := k) M.D (i+1)) e).trans ?_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_zsmul,rowH_natural]

/-- Products indexed by nonempty slots should give precisely the classes
annihilated by all zero insertions. -/
structure Products (k : ℕ) where
  eval : ∀ i, Cobar.V p n i (k+1) →+ CohRow M i k
  inj : ∀ i, Function.Injective (eval i)
  image : ∀ i x, ReducedH M i x ↔ ∃ v, eval i v = x
  differential : ∀ i v, eval (i+1) (Cobar.δ p n i (k+1) v) = facesH M i (eval i v)

def normalizedClass (a : Normal M i k) : CohRow M i k :=
  cls M (Column.extend (Y M) a)

lemma normalized_image (x : CohRow M i k) :
    ReducedH M i x ↔ ∃ a : Normal M i k, normalizedClass M a = x := by
  constructor
  · obtain ⟨a,rfl⟩ := rowH_onto (p := p) (k := k) M.D i x
    intro h
    let z : Raw M i k := a
    obtain ⟨b,t,ht⟩ := Column.reduced_iff (Y M) z ((cls_reduced M z).mpr h)
    refine ⟨b,Eq.symm ((rowH_eq M.D i a _).mpr ⟨t,?_⟩)⟩
    exact sub_eq_iff_eq_add.mp ht
  · rintro ⟨a,rfl⟩
    exact (cls_reduced M _).mp (Column.reduced_extend (Y M) a)

lemma normalized_zero (a : Normal M i k) :
    normalizedClass M a = 0 ↔
      Column.Exact (K := Column.norm (Y M)) (p := p) (i := i) (j := k+1) a.val :=
  (rowH_zero M (k := k) (i := i) (Column.extend (Y M) a)).trans
    (Column.extend_exact (Y M) a)

lemma normalized_sub (a b : Normal M i k) :
    normalizedClass M (Column.diff a b) = normalizedClass M a - normalizedClass M b := by
  let f := rowH (p := p) (k := k) M.D i
  let u : closed (chains M.D i) p k := Column.extend (Y M) a
  let v : closed (chains M.D i) p k := Column.extend (Y M) b
  refine Eq.trans ?_ (map_sub f u v)
  exact congrArg f (Subtype.ext (Preadditive.comp_sub _ _ _))

variable {M}
lemma Products.exists_value (c : Products M k) (a : Normal M i k) :
    ∃ v, c.eval i v = normalizedClass M a :=
  (c.image i _).mp ((normalized_image M _).mpr ⟨a,rfl⟩)

def Products.coordinates (c : Products M k) :
    Column.Coordinates (Column.norm (Y M)) p n (k+1) where
  read _ a := (c.exists_value a).choose
  onto i v := by
    obtain ⟨a,ha⟩ := (normalized_image M _).mp ((c.image i _).mpr ⟨v,rfl⟩)
    exact ⟨a,c.inj i ((c.exists_value a).choose_spec.trans ha)⟩
  sub i a b := by
    apply c.inj i
    rw [map_sub,(c.exists_value a).choose_spec,(c.exists_value b).choose_spec,
      (c.exists_value (Column.diff a b)).choose_spec,normalized_sub]
  kernel i a := by
    rw [← (c.inj i).eq_iff,map_zero,(c.exists_value a).choose_spec,normalized_zero]
  faces i a := by
    apply c.inj (i+1)
    rw [(c.exists_value (Column.horiz a)).choose_spec,c.differential,
      (c.exists_value a).choose_spec]
    unfold normalizedClass
    rw [Column.extend_horiz,cls_faces]

end IndexGeometry.TOP05.UniversalOddUpperBound.Vertical

namespace IndexGeometry.TOP05.UniversalOddUpperBound
open CategoryTheory JointGeometry.Spectra.Specs
open UniversalHomologySpec OddPowerSpec EMRepresentSpec SmashSpec
open scoped Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Vertical
open Bar

variable {p n i : ℕ} (M : Model (ZMod p) n)

abbrev rowBase (i : ℕ) := (rowSpace M.D i).toBasedSpace

abbrev projection (i : ℕ) (t : Fin i) : BasedMap (rowBase M i) (K (ZMod p) n) :=
  realizeMap M (coordinate M.D t)

abbrev face (i : ℕ) (r : Fin (i+2)) : BasedMap (rowBase M (i+1)) (rowBase M i) :=
  rowMap M (SimplexCategory.δ r)

abbrev insertion (i : ℕ) (r : Fin (i+1)) : BasedMap (rowBase M i) (rowBase M (i+1)) :=
  rowMap M (SimplexCategory.σ r)

lemma projection_face (r : Fin (i+2)) (t : Fin i) :
    (projection M i t).comp (face M i r) =
      realizeMap M (restrictRow M.D (SimplexCategory.δ r) ≫ coordinate M.D t) := by
  apply BasedMap.ext
  intro z
  change _ = M.h (SSet.toTop.map (_ ≫ _) z)
  rw [SSet.toTop.map_comp]
  rfl

/-- At a merged coordinate the generator pulls back primitively.
Every other coordinate is carried unchanged to one side of the cut. -/
lemma face_generator {P : Powers.{0} p} {B : Beta.{0} p}
    (ι : Family.{0}) (hr : Represents ι) (hp : p ≠ 2) (hP : Laws P) (hB : IsBeta B)
    (i : ℕ) (r : Fin (i+2)) (t : Fin i) (w : Word) :
    let a := act (powers P B n hp) (ι (ZMod p) n) w
    pullH (face M i r) (ZMod p) _ (pullH (projection M i t) (ZMod p) _ a) =
      (if t.val < r.val then pullH (projection M (i+1) t.castSucc) (ZMod p) _ a else 0) +
      (if r.val ≤ t.val+1 then pullH (projection M (i+1) t.succ) (ZMod p) _ a else 0) := by
  intro a
  rw [← EMNormalization.pull_comp,projection_face]
  rcases lt_trichotomy r.val (t.val+1) with h | h | h
  · have e : restrictRow M.D (SimplexCategory.δ r) ≫ coordinate M.D t =
        coordinate M.D t.succ := by
      apply NatTrans.ext
      funext l
      apply ConcreteCategory.hom_ext
      intro z
      have u := face_coordinate M.D r t l z
      rw [ite_eq_right (by omega),ite_eq_left (by omega),zero_add] at u
      exact u
    rw [ite_eq_right (by omega),ite_eq_left (by omega),zero_add,e]
  · have e : r = t.castSucc.succ := Fin.ext h
    subst r
    rw [ite_eq_left (by simp),ite_eq_left (by simp)]
    exact inner_primitive M ι hr hp hP hB t w
  · have e : restrictRow M.D (SimplexCategory.δ r) ≫ coordinate M.D t =
        coordinate M.D t.castSucc := by
      apply NatTrans.ext
      funext l
      apply ConcreteCategory.hom_ext
      intro z
      have u := face_coordinate M.D r t l z
      rw [ite_eq_left (by omega),ite_eq_right (by omega),add_zero] at u
      exact u
    rw [ite_eq_left (by omega),ite_eq_right (by omega),add_zero,e]

lemma reduced_iff_kernel {k : ℕ} (i : ℕ) (z : CohRow M i k) :
    ReducedH M i z ↔ RowProduct.InsertionKernel (p := p) (j := k+1) (insertion M) i z := by
  cases i <;> exact Iff.rfl

/-- Evaluation in the coordinates of a bar row identifies the normalized
vertical cohomology and its horizontal map with the reduced cobar complex. -/
theorem products_of_free {P : Powers.{0} p} {B : Beta.{0} p}
    (ι : Family.{0}) (hr : Represents ι) (prime : Nat.Prime p) (odd : Odd p)
    (hp : p ≠ 2) (hP : Laws P) (hB : IsBeta B) (hn : 0 < n)
    (hf : UniversalHomologySpec.Free (powers P B n hp) (ι (ZMod p) n)) (k : ℕ) :
    Nonempty (Products M k) := by
  let A := powers P B n hp
  let x := ι (ZMod p) n
  obtain ⟨c,hc,hbasis⟩ := hf
  let v : ∀ i, (RowProduct.T M.D i).obj (Opposite.op ⦋0⦌) :=
    fun i => (tuple M.D i ⦋0⦌).symm 0
  let q : ∀ i, Fin i → (RowProduct.T M.D i ⟶ underlying M.D) :=
    fun _ t => coordinate M.D t
  let b : ∀ i, Cups p (pt (rowBase M i)) := fun i => OddPower.cups p _
  have hb : ∀ i, IsCup (b i) := fun _ => OddPower.cups_spec p _
  have hq : ∀ i l, Function.Bijective (fun z : (RowProduct.T M.D i).obj l =>
      fun r => (show M.D.obj l from (q i r).app l z)) :=
    fun i l => (tuple M.D i l.unop).bijective
  have h := RowProduct.basis prime odd hn c A x hc hbasis M v q (projection M)
    (insertion M) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hq
    (fun _ r l z => tuple_insert_zero M.D l.unop r z)
    (fun _ r l z a => tuple_insert_other M.D l.unop r z a)
    b hb (k+1) (Nat.succ_pos k)
  refine ⟨⟨fun i => RowProduct.evalHom c A x (b i) (projection M i) prime,
    fun i => (h i).1, fun i z => (reduced_iff_kernel M i z).trans ((h i).2 z), ?_⟩⟩
  exact RowProduct.differential c A x (rowBase M) b (projection M) (face M)
    prime hc hb (face_generator M ι hr hp hP hB) (k+1) (Nat.succ_pos k)

end Vertical

theorem compare_column :
  ∀ (ι : Family.{0}), Represents ι →
  ∀ p : ℕ, Nat.Prime p → (hp : Odd p) →
  ∀ (P : Powers.{0} p) (B : Beta.{0} p), Laws P → IsBeta B →
  ∀ n : ℕ, 0 < n →
    let A := fun m => powers P B m (by rintro rfl; obtain ⟨k,hk⟩ := hp; omega)
    UniversalHomologySpec.Free (A n) (ι (ZMod p) n) →
    ∀ M : Bar.Model (ZMod p) n,
    let X := Bar.rows M.D
    ∀ k : ℕ, 2*n+1 < k+1 → ∀ i : ℕ, i < k+2 →
    ∃ f : Filtered X p (k+1) i → Cobar.Cycles p n i (k+1-i),
      ∀ x y, Cobar.Boundary ((f x).val - (f y).val) →
        ∃ z : Filtered X p (k+1) (i+1), ∃ t : (totalChains X).X k ⟶ ModuleCat.of ℤ (ZMod p),
          x.val.val - y.val.val = (totalChains X).d (k+1) k ≫ t + z.val.val := by
  intro ι hr p prime odd P B hP hB n hn A hf M X k _ i hi
  by_cases ht : i = k+1
  · subst i
    exact compare_top M k
  have hp : p ≠ 2 := by
    rintro rfl
    obtain ⟨m,hm⟩ := odd
    omega
  refine compare_of_coordinates (X := X) hi ?_
  change Column.Coordinates (Column.norm (Vertical.Y M)) p n (k+1-i)
  generalize he : k+1-i = j
  cases j with
  | zero => omega
  | succ j =>
    exact (Vertical.products_of_free M ι hr prime odd hp hP hB hn hf j).some.coordinates

end IndexGeometry.TOP05.UniversalOddUpperBound
