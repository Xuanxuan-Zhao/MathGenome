import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.RelativeCohomologyKunneth
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Cellular
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.UniversalSquares
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PowerLift
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ProductsSmashComparison
import Mathlib.GroupTheory.SemidirectProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.IteratedPower
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas

noncomputable section
namespace IndexGeometry.TOP05.IteratedPower
open PowerLiftSpec UniversalSquaresSpec SteenrodSpec IteratedPowerSpec
open JointGeometry.Cartan.Specs (regrade)
open Polynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

lemma support (S : Squares) (Y : TopCat.{0}) (n d : ℕ) (x : Abs Y n)
    (l : Abs Y (n+d) →ₗ[k] k) (j : Fin (d+1))
    (h : n < j.val ∨ n+j.val < d-j.val) : entry S Y n d x l j = 0 := by
  have hz : S.Sq Y (n+j.val) (d-j.val) (S.Sq Y n j.val x) = 0 := by
    rcases h with hj|hi
    · rw [S.laws.absolute_unstable Y n j.val hj, LinearMap.zero_apply, map_zero]
    · rw [S.laws.absolute_unstable Y _ _ hi, LinearMap.zero_apply]
  unfold entry Squares.compose
  rw [hz]
  have zero_shift {a b : ℕ} (e : a = b) :
      regrade (fun i => JointGeometry.Homology.Specs.HC k Y i) e 0 = 0 := by
    subst b
    rfl
  rw [zero_shift, zero_shift, map_zero]

/-- Multiply by the homogeneous denominator before cancellation. -/
lemma clear_left (z : R) (n d i j : ℕ) (hd : i+j = d)
    (hi : i ≤ n+j) (hj : j ≤ n) :
    (z+z^2)^d * (z^(n+j-i) * (1*z+1^2)^(n-j)) =
      (z+z^2)^n * ((1+z)^i * (z^2)^j) := by
  rw [show z+z^2 = z*(1+z) by ring, one_mul, one_pow, add_comm z 1,
    mul_pow, mul_pow, ← pow_mul]
  rw [show z^d * (1+z)^d * (z^(n+j-i) * (1+z)^(n-j)) =
    z^(d+(n+j-i)) * (1+z)^(d+(n-j)) by rw [pow_add,pow_add]; ring,
    show d+(n+j-i) = n+2*j by omega, show d+(n-j) = n+i by omega,
    pow_add, pow_add]
  ring

lemma clear_right (z : R) (n d i j : ℕ) (hd : i+j = d) (hj : j ≤ n) :
    (z+z^2)^d * ((1 : R)^(n+j-i) * (z*1+z^2)^(n-j)) =
      (z+z^2)^n * ((z+z^2)^i * 1^j) := by
  rw [one_pow,one_pow,one_mul,mul_one,mul_one,← pow_add,← pow_add,
    show d+(n-j) = n+i by omega]

lemma denominator : (X : R) + X^2 ≠ 0 := by
  rw [show (X : R)+X^2 = X*(1+X) by ring]
  apply mul_ne_zero X_ne_zero
  intro h
  have e := congrArg (constantCoeff (R := k)) h
  simp at e

lemma specialize (n d : ℕ) (a : Fin (d+1) → k)
    (ha : ∀ j : Fin (d+1), n < j.val ∨ n+j.val < d-j.val → a j = 0)
    (hs : expansion n d a X 1 = expansion n d a 1 X) :
    total d a (1+X) (X^2) = total d a (X+X^2) 1 := by
  apply mul_left_cancel₀ (pow_ne_zero n denominator)
  calc
    _ = (X+X^2)^d * expansion n d a X 1 := by
      unfold total expansion
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : n < j.val ∨ n+j.val < d-j.val
      · simp [ha j h]
      push Not at h
      have he := clear_left X n d (d-j.val) j.val (by omega) h.2 h.1
      linear_combination -C (a j) * he
    _ = (X+X^2)^d * expansion n d a 1 X := by rw [hs]
    _ = _ := by
      unfold total expansion
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : n < j.val
      · simp [ha j (.inl h)]
      have he := clear_right X n d (d-j.val) j.val (by omega) (by omega)
      linear_combination C (a j) * he

theorem identity_of_formal (h : IteratedPowerSpec.formalSymmetry) :
    IteratedPowerSpec.identity := by
  intro S Y n d x l z
  have he := specialize n d _ (support S Y n d x l) (h S Y n d x l X 1)
  have e := congrArg (eval₂RingHom (C : k →+* R) z) he
  simpa [total, map_sum, eval₂_pow] using e

open CategoryTheory JointGeometry.Spectra.Specs
open P202Specs.RelativeSingularChains
open P202Specs.CupProduct (hPullback)
open SmashSpec
open RealProjectiveSpec (E projection)

section Grid

variable {B : Data.{0}} {d : ℕ}

/-- An involution on the Borel pair fixes bottom cohomology whenever
restriction lands in a group with at most one nonzero element. -/
lemma rigid (e : B.E) (inj : Function.Injective (pull (fiber B e) d))
    (small : ∀ a b : Class B.W d, a ≠ 0 → b ≠ 0 → a = b)
    (F : borel B ⟶ borel B) (inv : F ≫ F = 𝟙 _) (v : H (borel B) d) :
    pull F d v = v := by
  have twicePull : pull F d (pull F d v) = v := by
    have eq := (P202.CohomologyPairs.functoriality k k).2.2.2 F F d
    rw [inv] at eq
    have hi := (P202.CohomologyPairs.functoriality k k).2.2.1 (borel B) d
    rw [hi] at eq
    exact congrArg (fun f : H (borel B) d ⟶ H (borel B) d => f v) eq.symm
  by_cases h : v = 0
  · rw [h,map_zero]
  apply inj
  apply small
  · intro he
    have hv := inj (he.trans (map_zero _).symm)
    rw [hv,map_zero] at twicePull
    exact h twicePull.symm
  · exact fun he => h (inj (he.trans (map_zero _).symm))

/-- The normalizer action on the two-parameter Borel construction.
The parameter involution exchanges the two copies of EC₂, and the
slot involution transposes the square. -/
lemma descendGrid (φ : B.G →* B.G) (l : C(B.E,B.E)) (f : BasedMap B.W B.W)
    (hl : ∀ g t, l (g • t) = φ g • l t) (hf : ∀ g x, f (g • x) = φ g • f x)
    (il : Function.Involutive l) (if' : Function.Involutive f) :
    ∃ F : borel B ⟶ borel B, F ≫ F = 𝟙 _ ∧
      ∀ t x, F.map (π B (t,x)) = π B (l t,f x) := by
  let L : Total B → Total B := Prod.map l f
  have c : Continuous L := l.continuous.prodMap f.hom.continuous
  let u : Orbit B → Orbit B := Quotient.map L (by
    rintro a b ⟨g,rfl⟩
    exact ⟨φ g, Prod.ext (hl g b.1).symm (hf g b.2).symm⟩)
  have cu : Continuous u := isQuotientMap_quotient_mk'.continuous_iff.mpr
    (continuous_quotient_mk'.comp c)
  let F : borel B ⟶ borel B := ⟨TopCat.ofHom ⟨u,cu⟩,by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨L z,(congrArg f (show z.2 = B.W.point from hz)).trans f.point_eq,rfl⟩⟩
  refine ⟨F,?_,fun _ _ => rfl⟩
  apply PairMap.ext
  apply TopCat.ext
  intro z
  obtain ⟨⟨t,x⟩,rfl⟩ := Quotient.mk_surjective z
  exact congrArg (π B) (Prod.ext (il t) (if' x))

lemma grid_symmetry (e : B.E) (inj : Function.Injective (pull (fiber B e) d))
    (small : ∀ a b : Class B.W d, a ≠ 0 → b ≠ 0 → a = b)
    (φ : B.G →* B.G) (l : C(B.E,B.E)) (f : BasedMap B.W B.W)
    (hl : ∀ g t, l (g • t) = φ g • l t) (hf : ∀ g x, f (g • x) = φ g • f x)
    (il : Function.Involutive l) (if' : Function.Involutive f)
    (Y : TopCat.{0}) (δ : twice Y ⟶ (borel B).space)
    (param : E → E → B.E) (diag : Y → B.W)
    (swap : ∀ s t, l (param s t) = param t s) (fixed : ∀ y, f (diag y) = diag y)
    (hd : ∀ y s t, δ ((y,projection s),projection t) = π B (param s t,diag y))
    (v : H (borel B) d) :
    hPullback k (interchange Y) d (hPullback k δ d (forget _ d v)) =
      hPullback k δ d (forget _ d v) := by
  obtain ⟨F,hF,hπ⟩ := descendGrid φ l f hl hf il if'
  have eq : interchange Y ≫ δ = δ ≫ F.map := by
    apply TopCat.ext
    rintro ⟨⟨y,s⟩,t⟩
    obtain ⟨s,rfl⟩ := Quot.mk_surjective s
    obtain ⟨t,rfl⟩ := Quot.mk_surjective t
    change δ ((y,projection t),projection s) = F.map (δ ((y,projection s),projection t))
    rw [hd,hd,hπ,swap,fixed]
  have fix : hPullback k F.map d (forget _ d v) = forget _ d v := by
    have h := congrArg (fun g : H (borel B) d ⟶ Abs (borel B).space d => g v)
      (P202.AlexanderDuality.relativeToAbsolute_naturality k _ _ F d)
    change forget _ d (pull F d v) = hPullback k F.map d (forget _ d v) at h
    rw [rigid e inj small F hF v] at h
    exact h.symm
  have functorial {U V Z : TopCat.{0}} (a : U ⟶ V) (b : V ⟶ Z) (x : Abs Z d) :
      hPullback k (a ≫ b) d x = hPullback k a d (hPullback k b d x) :=
    congrArg (fun h : Abs Z d ⟶ Abs U d => h x)
      ((P202Specs.CohomologyPairs.ordinaryCohomologyFunctor k k (d : ℤ)).map_comp b.op a.op)
  rw [← functorial,eq,functorial,fix]

end Grid

section Concrete
open SpaceBridge (smashPoint)
variable {V : BasedSpace.{0}}
abbrev GridSpace (V : BasedSpace.{0}) := sq (sq V)
def box (a b c d : V) : GridSpace V :=
  smashPoint _ _ (smashPoint V V a b) (smashPoint V V c d)

lemma boxes (w : GridSpace V) : ∃ a b c d : V, w = box a b c d := by
  obtain ⟨⟨x,y⟩,rfl⟩ := Quot.mk_surjective w
  obtain ⟨⟨a,b⟩,rfl⟩ := Quot.mk_surjective x
  obtain ⟨⟨c,d⟩,rfl⟩ := Quot.mk_surjective y
  exact ⟨a,b,c,d,rfl⟩

structure Transpose (V : BasedSpace.{0}) where
  f : BasedMap (GridSpace V) (GridSpace V)
  move : ∀ a b c d, f (box a b c d) = box a c b d

variable (D : Double (sq V)) (T : Transpose V)

lemma Transpose.inv : Function.Involutive T.f := by
  intro w
  obtain ⟨a,b,c,d,rfl⟩ := boxes w
  rw [T.move,T.move]

abbrev row (g : C₂) (x : GridSpace V) := D.wa.smul g x
def col (g : C₂) (x : GridSpace V) := T.f (row D g (T.f x))

lemma row_one (x : GridSpace V) : row D 1 x = x := D.wa.one_smul x
lemma col_one (x : GridSpace V) : col D T 1 x = x := by
  rw [col,row_one,T.inv x]
lemma row_move (a b c d : V) : row D τ (box a b c d) = box c d a b :=
  D.swap _ _
lemma col_move (a b c d : V) : col D T τ (box a b c d) = box b a d c := by
  rw [col,T.move,row_move,T.move]

lemma splitC (g : C₂) : g = 1 ∨ g = τ := by
  change g.toAdd = (0 : ZMod 2) ∨ g.toAdd = 1
  exact (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) _

lemma commute (g h : C₂) (x : GridSpace V) :
    col D T g (row D h x) = row D h (col D T g x) := by
  obtain ⟨a,b,c,d,rfl⟩ := boxes x
  rcases splitC g with rfl|rfl <;> rcases splitC h with rfl|rfl <;>
    simp only [row_one,col_one,row_move,col_move]

@[instance_reducible] def gridAct : MulAction (C₂ × C₂) (GridSpace V) where
  smul g x := row D g.2 (col D T g.1 x)
  one_smul x := (row_one D _).trans (col_one D T x)
  mul_smul g h x := by
    change row D (g.2*h.2) (col D T (g.1*h.1) x) =
      row D g.2 (col D T g.1 (row D h.2 (col D T h.1 x)))
    rw [commute]
    have m (a b : C₂) (w : GridSpace V) : row D (a*b) w = row D a (row D b w) :=
      D.wa.mul_smul a b w
    rw [m]
    simp only [col,m,T.inv _]

@[instance_reducible] def paramAct : MulAction (C₂ × C₂) (E × E) where
  smul g x := (D.ea.smul g.1 x.1,D.ea.smul g.2 x.2)
  one_smul _ := Prod.ext (D.ea.one_smul _) (D.ea.one_smul _)
  mul_smul _ _ _ := Prod.ext (D.ea.mul_smul _ _ _) (D.ea.mul_smul _ _ _)

def grid : Data.{0} := by
  letI := D.haus
  letI := D.contract
  letI := D.ea
  letI := D.ec
  letI := D.free
  letI := D.wa
  letI := D.wc
  letI := paramAct D
  letI := gridAct D T
  refine { G := C₂ × C₂, E := E × E, W := GridSpace V, ec := ?_, free := ?_,
           wc := ?_, fixed := ?_ }
  · constructor
    intro g
    exact ((continuous_const_smul g.1).comp continuous_fst).prodMk
      ((continuous_const_smul g.2).comp continuous_snd)
  · constructor
    intro g h x e
    exact Prod.ext (IsCancelSMul.right_cancel g.1 h.1 x.1 (congrArg Prod.fst e))
      (IsCancelSMul.right_cancel g.2 h.2 x.2 (congrArg Prod.snd e))
  · constructor
    intro g
    exact (continuous_const_smul g.2).comp (T.f.hom.continuous.comp
      ((continuous_const_smul g.1).comp T.f.hom.continuous))
  · intro g
    change row D g.2 (T.f (row D g.1 (T.f (GridSpace V).point))) = _
    have fix (a : C₂) : row D a (GridSpace V).point = (GridSpace V).point := D.fixed a
    rw [T.f.point_eq,fix,T.f.point_eq,fix]

lemma conjugate (g : C₂ × C₂) (x : GridSpace V) :
    T.f (row D g.2 (col D T g.1 x)) = row D g.1 (col D T g.2 (T.f x)) := by
  rw [← commute]
  simp only [col,T.inv _]


def exchange : C₂ × C₂ →* C₂ × C₂ where
  toFun := Prod.swap
  map_one' := rfl
  map_mul' _ _ := rfl

lemma gridFour (n : ℕ) (U : Double (sq (K n))) (L : Transpose (K n)) :
    FourAction (grid U L) n (Homeomorph.refl _) := by
  refine ⟨rfl,?_⟩
  rintro ⟨g,h⟩
  let a : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let b : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  change ∃ σ : Equiv.Perm (Fin 4), ∀ x : Fin 4 → K n, row U h (col U L g (box (x 0) (x 1) (x 2) (x 3))) =
    box (x (σ 0)) (x (σ 1)) (x (σ 2)) (x (σ 3))
  rcases splitC g with rfl|rfl <;> rcases splitC h with rfl|rfl
  · exact ⟨1,fun x => by rw [row_one,col_one]; rfl⟩
  · exact ⟨b,fun x => by rw [col_one,row_move]; rfl⟩
  · exact ⟨a,fun x => by rw [row_one,col_move]; rfl⟩
  · exact ⟨a*b,fun x => by rw [col_move,row_move]; rfl⟩

lemma concrete_symmetry (e : E) {d : ℕ}
    (inj : Function.Injective (pull (fiber (grid D T) (e,e)) d))
    (small : ∀ a b : Class (GridSpace V) d, a ≠ 0 → b ≠ 0 → a = b)
    (Y : TopCat.{0}) (δ : twice Y ⟶ (borel (grid D T)).space)
    (r : Y → V)
    (hd : ∀ y s t, δ ((y,projection s),projection t) =
      π (grid D T) ((s,t),box (r y) (r y) (r y) (r y)))
    (v : H (borel (grid D T)) d) :
    hPullback k (interchange Y) d (hPullback k δ d (forget _ d v)) =
      hPullback k δ d (forget _ d v) :=
  grid_symmetry (B := grid D T) (e,e) inj small exchange
    ⟨Prod.swap,continuous_swap⟩ T.f (fun _ _ => rfl) (conjugate D T)
    (fun _ => rfl) T.inv Y δ Prod.mk (fun y => box (r y) (r y) (r y) (r y))
    (fun _ _ => rfl) (fun _ => T.move _ _ _ _) hd v

end Concrete

section WreathModel
open SpaceBridge (smashPoint)
def twist : C₂ →* MulAut (C₂ × C₂) where
  toFun g := if g = 1 then 1 else MulEquiv.prodComm
  map_one' := rfl
  map_mul' g h := by
    rcases splitC g with rfl|rfl <;> rcases splitC h with rfl|rfl <;>
      apply MulEquiv.ext <;> intro x <;> rfl

abbrev Wr := (C₂ × C₂) ⋊[twist] C₂
abbrev Triple := E × E × E
variable {V : BasedSpace.{0}} (D : Double V) (U : Double (sq V))

def moveE (g : Wr) (x : Triple) : Triple :=
  if g.right = 1 then
    (D.ea.smul g.left.1 x.1,D.ea.smul g.left.2 x.2.1,D.ea.smul g.right x.2.2)
  else
    (D.ea.smul g.left.1 x.2.1,D.ea.smul g.left.2 x.1,D.ea.smul g.right x.2.2)

lemma emul (a b : C₂) (x : E) : D.ea.smul (a*b) x = D.ea.smul a (D.ea.smul b x) := D.ea.mul_smul _ _ _
lemma eone (x : E) : D.ea.smul 1 x = x := D.ea.one_smul _

lemma moveE_mul (g h : Wr) (x : Triple) : moveE D (g*h) x = moveE D g (moveE D h x) := by
  rcases g with ⟨a,b⟩
  rcases h with ⟨c,d⟩
  have ne : τ ≠ 1 := by decide
  have sqτ : τ * τ = 1 := rfl
  rcases splitC b with rfl|rfl <;> rcases splitC d with rfl|rfl <;>
    simp [moveE,twist,ne,sqτ,-SemidirectProduct.mk_eq_inl_mul_inr, emul D, eone D]
  exact (eone D x.2.2).symm.trans (emul D τ τ x.2.2)

@[instance_reducible] def wrE : MulAction Wr Triple where
  smul := moveE D
  one_smul _ := Prod.ext (D.ea.one_smul _) (Prod.ext (D.ea.one_smul _) (D.ea.one_smul _))
  mul_smul := moveE_mul D

lemma wrFree : letI := wrE D; IsCancelSMul Wr Triple := by
  let := D.ea
  let := D.free
  let := wrE D
  constructor
  rintro ⟨a,b⟩ ⟨c,d⟩ x h
  change moveE D ⟨a,b⟩ x = moveE D ⟨c,d⟩ x at h
  have last (g : Wr) : (moveE D g x).2.2 = D.ea.smul g.right x.2.2 := by
    unfold moveE
    split <;> rfl
  have e := congrArg (fun p : Triple => p.2.2) h
  rw [last,last] at e
  have bd : b = d := IsCancelSMul.right_cancel b d x.2.2 e
  subst d
  congr 1
  unfold moveE at h
  dsimp only at h
  split at h <;> exact Prod.ext
    (IsCancelSMul.right_cancel a.1 c.1 _ (congrArg Prod.fst h))
    (IsCancelSMul.right_cancel a.2 c.2 _ (congrArg (fun p : Triple => p.2.1) h))

def onPair (a : C₂) : BasedMap (sq V) (sq V) :=
  ⟨⟨D.wa.smul a,D.wc.continuous_const_smul a⟩,D.fixed a⟩
def inner (a : C₂ × C₂) := SmashComparison.sm (onPair D a.1) (onPair D a.2)

lemma inner_pair (a : C₂ × C₂) (x y : sq V) :
    inner D a (smashPoint _ _ x y) =
      smashPoint _ _ (D.wa.smul a.1 x) (D.wa.smul a.2 y) := rfl

lemma inner_mul (a b : C₂ × C₂) (x : GridSpace V) :
    inner D (a*b) x = inner D a (inner D b x) := by
  obtain ⟨⟨u,v⟩,rfl⟩ := (SmashComparison.quot (sq V) (sq V)).surjective x
  change inner D (a*b) (smashPoint _ _ u v) = inner D a (inner D b (smashPoint _ _ u v))
  rw [inner_pair,inner_pair,inner_pair,Prod.fst_mul,Prod.snd_mul]
  exact congrArg₂ (smashPoint _ _) (D.wa.mul_smul _ _ _) (D.wa.mul_smul _ _ _)

lemma inner_one (x : GridSpace V) : inner D 1 x = x := by
  obtain ⟨a,b,c,d,rfl⟩ := boxes x
  unfold box
  rw [inner_pair,Prod.fst_one,Prod.snd_one]
  exact congrArg₂ (smashPoint _ _) (D.wa.one_smul _) (D.wa.one_smul _)

lemma row_inner (g : C₂) (a : C₂ × C₂) (x : GridSpace V) :
    row U g (inner D a x) = inner D (twist g a) (row U g x) := by
  rcases splitC g with rfl|rfl
  · rw [row_one,row_one,map_one]; rfl
  obtain ⟨a',b,c,d,rfl⟩ := boxes x
  unfold box row
  have sw (x y : sq V) : U.wa.smul τ (smashPoint _ _ x y) = smashPoint _ _ y x := U.swap x y
  rw [inner_pair,sw,sw,inner_pair]
  rfl

@[instance_reducible] def wrW : MulAction Wr (GridSpace V) where
  smul g x := inner D g.left (row U g.right x)
  one_smul x := (inner_one D _).trans (row_one U x)
  mul_smul g h x := by
    change inner D (g*h).left (row U (g*h).right x) =
      inner D g.left (row U g.right (inner D h.left (row U h.right x)))
    rw [row_inner,SemidirectProduct.mul_left,inner_mul]
    exact congrArg _ (congrArg _ (U.wa.mul_smul g.right h.right x))


def wrData : Data.{0} := by
  letI := D.haus
  letI := D.contract
  letI := wrE D
  letI := wrW D U
  letI : Finite Wr := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  refine { G := Wr, E := Triple, W := GridSpace V, free := wrFree D,
           ec := ?_, wc := ?_, fixed := ?_ }
  · constructor
    intro g
    change Continuous (moveE D g)
    have c (a : C₂) : Continuous (D.ea.smul a) := D.ec.continuous_const_smul a
    unfold moveE
    by_cases h : g.right = 1 <;> simp only [h,ite_true,ite_false] <;> fun_prop
  · constructor
    intro g
    exact (inner D g.left).hom.continuous.comp (U.wc.continuous_const_smul g.right)
  · intro g
    exact (congrArg (inner D g.left) (U.fixed g.right)).trans (inner D g.left).point_eq

lemma inner_moves (g : C₂ × C₂) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ x, inner D g (four V x) = four V (x ∘ σ) := by
  have one (x : sq V) : D.wa.smul 1 x = x := D.wa.one_smul _
  have sw (x y : V) : D.wa.smul τ (smashPoint _ _ x y) = smashPoint _ _ y x := D.swap x y
  rcases g with ⟨a,b⟩
  rcases splitC a with rfl|rfl <;> rcases splitC b with rfl|rfl
  · exact ⟨1,fun x => inner_one D (four V x)⟩
  · refine ⟨Equiv.swap 2 3,fun x => ?_⟩
    simp only [four,inner_pair,one,sw]; rfl
  · refine ⟨Equiv.swap 0 1,fun x => ?_⟩
    simp only [four,inner_pair,one,sw]; rfl
  · refine ⟨Equiv.swap 0 1 * Equiv.swap 2 3,fun x => ?_⟩
    simp only [four,inner_pair,sw]; rfl

def wreath {n : ℕ} (B : Double (K n)) (A : Double (sq (K n))) : Wreath n B := by
  have one (x : sq (K n)) : B.wa.smul 1 x = x := B.wa.one_smul _
  have sw (x y : K n) : B.wa.smul τ (smashPoint _ _ x y) = smashPoint _ _ y x := B.swap x y
  refine { A := wrData B A, h := Homeomorph.refl _, param := Homeomorph.refl _,
           left := (⟨(τ,1),1⟩ : Wr), right := (⟨(1,τ),1⟩ : Wr), outer := (⟨1,τ⟩ : Wr),
           fourAction := ?_, size := ?_, el := ?_, er := ?_, eo := ?_,
           wl := ?_, wr := ?_, wo := ?_ }
  · refine ⟨rfl,?_⟩
    rintro ⟨g,h⟩
    obtain ⟨σ,hσ⟩ := inner_moves B g
    change ∃ p : Equiv.Perm (Fin 4), ∀ x,
      inner B g (row A h (four (K n) x)) = four (K n) (x ∘ p)
    rcases splitC h with rfl|rfl
    · exact ⟨σ,fun x => by rw [row_one,hσ]⟩
    let b : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    refine ⟨b*σ,fun x => ?_⟩
    have e : row A τ (four (K n) x) = four (K n) (x ∘ b) := row_move A _ _ _ _
    rw [e,hσ]; rfl
  · change Nat.card Wr = 8
    rw [SemidirectProduct.card,Nat.card_prod]
    have two : Nat.card C₂ = 2 := by rw [Nat.card_eq_fintype_card]; decide
    rw [two]
  · intro a b c
    exact Prod.ext rfl (Prod.ext (eone B b) (eone B c))
  · intro a b c
    exact Prod.ext (eone B a) (Prod.ext rfl (eone B c))
  · intro a b c
    exact Prod.ext (eone B b) (Prod.ext (eone B a) rfl)
  · intro x
    change inner B (τ,1) (row A 1 (four _ x)) = four _ _
    simp only [row_one,four,inner_pair,sw,one]; rfl
  · intro x
    change inner B (1,τ) (row A 1 (four _ x)) = four _ _
    simp only [row_one,four,inner_pair,sw,one]; rfl
  · intro x
    exact (inner_one B _).trans (row_move A (x 0) (x 1) (x 2) (x 3))


/-- Embedding of simultaneous inner flips and the independent outer flip. -/
def diagonalGroup : C₂ × C₂ →* Wr where
  toFun g := ⟨(g.1,g.1),g.2⟩
  map_one' := rfl
  map_mul' g h := by
    rcases g with ⟨a,b⟩
    rcases splitC b with rfl|rfl <;> rfl

lemma diagonalGroup_injective : Function.Injective diagonalGroup :=
  Function.LeftInverse.injective (g := fun x : Wr => (x.left.1,x.right)) (fun _ => rfl)

def repeatInner : C(E × E,Triple) :=
  ⟨fun x => (x.1,x.1,x.2),continuous_fst.prodMk continuous_id⟩

lemma sameE {Y : BasedSpace.{0}} (U : Double Y) (g : C₂) (t : E) : D.ea.smul g t = U.ea.smul g t := by
  rcases splitC g with rfl|rfl
  · rw [eone,eone]
  have h := (U.sheets t _).mp ((D.sheets t _).mpr (.inr rfl))
  exact h.resolve_left fun he =>
    (by decide : τ ≠ 1) (@IsCancelSMul.right_cancel C₂ E D.ea.toSMul D.free τ 1 t
      (he.trans (eone D t).symm))

lemma repeat_equivariant (g : C₂ × C₂) (p : E × E) :
    repeatInner ((paramAct U).smul g p) = moveE D (diagonalGroup g) (repeatInner p) := by
  change (U.ea.smul g.1 p.1,U.ea.smul g.1 p.1,U.ea.smul g.2 p.2) =
    moveE D ⟨(g.1,g.1),g.2⟩ (p.1,p.1,p.2)
  unfold moveE
  split <;> simp only [sameE D U]

lemma slots_equivariant (T : Transpose V) (g : C₂ × C₂) (w : GridSpace V) :
    (gridAct U T).smul g w = (wrW D U).smul (diagonalGroup g) w := by
  change row U g.2 (col U T g.1 w) = inner D (g.1,g.1) (row U g.2 w)
  rw [← commute]
  generalize row U g.2 w = y
  obtain ⟨a,b,c,d,rfl⟩ := boxes y
  rcases g with ⟨g,h⟩
  rcases splitC g with rfl|rfl
  · exact (col_one U T _).trans (inner_one D _).symm
  · have sw (x y : V) : D.wa.smul τ (smashPoint _ _ x y) = smashPoint _ _ y x := D.swap x y
    dsimp only
    rw [col_move]
    simp only [box,inner_pair,sw]

lemma restrict_wreath (hr : UniversalSquaresSpec.fourRestriction)
    {n : ℕ} (hn : 0 < n) (a : Class (K n) n)
    (B : Double (K n)) (A : Double (sq (K n))) (T : Transpose (K n)) :
    ∃ F : borel (grid A T) ⟶ borel (wrData B A),
      (∀ (s t : E) (x : GridSpace (K n)),
        F.map (π (grid A T) ((s,t),x)) = π (wrData B A) ((s,s,t),x)) ∧
      ∀ z, FourLift (wrData B A) n (Homeomorph.refl _) a z →
        FourLift (grid A T) n (Homeomorph.refl _) a (pull F _ z) := by
  obtain ⟨F,hF,hz⟩ := (hr n hn a _ _ (gridFour n A T)).2.2
    (wrData B A) (Homeomorph.refl _) (wreath B A).fourAction
    diagonalGroup repeatInner (BasedMap.id _) (repeat_equivariant B A)
    (slots_equivariant B A T) (fun _ => rfl)
  exact ⟨F,fun s t x => hF (s,t) x,hz⟩

end WreathModel

section Quotients
open SpaceBridge (smashPoint)
open P202Specs.GoodPairQuotient (quotientPairMap collapseSetoid)
open private compactlyGenerated_prod_compact compactlyGenerated_kification
  continuous_from_kification_id continuous_to_kification from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

abbrev label (A : Data.{0}) (p : KT A) := tag A p.1 p.2

lemma label_quot (A : Data.{0}) : Topology.IsQuotientMap (label A) :=
  (show Topology.IsQuotientMap (quotientPairMap (KB A)).map from isQuotientMap_quotient_mk').comp
    (show Topology.IsQuotientMap (kpπ A) from ⟨⟨rfl⟩,Quotient.mk_surjective⟩)

lemma tag_cases (A : Data.{0}) {t s : A.E} {x y : A.W}
    (h : tag A t x = tag A s y) :
    (∃ g : A.G, t = g • s ∧ x = g • y) ∨ (x = A.W.point ∧ y = A.W.point) := by
  have e : (collapseSetoid (KB A)).r (π A (t,x)) (π A (s,y)) := Quotient.exact h
  have base (u : A.E) (w : A.W) (hw : π A (u,w) ∈ (KB A).subspace) :
      w = A.W.point := by
    obtain ⟨⟨v,z⟩,hz,hz'⟩ := hw
    obtain ⟨g,hg⟩ := Quotient.exact (show π A (u,w) = π A (v,z) from hz'.symm)
    exact (congrArg Prod.snd hg).symm.trans
      ((congrArg (g • ·) (show z = A.W.point from hz)).trans (A.fixed g))
  rcases e with eq | ⟨hx,hy⟩
  · obtain ⟨g,hg⟩ := Quotient.exact eq
    exact .inl ⟨g,(congrArg Prod.fst hg).symm,(congrArg Prod.snd hg).symm⟩
  · exact .inr ⟨base _ _ hx,base _ _ hy⟩

lemma smash_cases {X : BasedSpace.{0}} {x y a b : X}
    (h : smashPoint X X x y = smashPoint X X a b) :
    (x = a ∧ y = b) ∨ ((x = X.point ∨ y = X.point) ∧ (a = X.point ∨ b = X.point)) := by
  by_cases e : x = X.point ∨ y = X.point
  ·
    let test : sq X → Prop := Quot.lift (fun p : X × X => p.1 = X.point ∨ p.2 = X.point)
      (fun _ _ hp => propext ⟨fun _ => hp.2,fun _ => hp.1⟩)
    exact .inr ⟨e,show test (smashPoint X X a b) from h ▸ (show test (smashPoint X X x y) from e)⟩
  · let test : sq X → Prop := Quot.lift (fun p : X × X => p = (x,y)) (by
      intro p q hp
      apply propext
      constructor
      · rintro rfl; exact (e hp.1).elim
      · rintro rfl; exact (e hp.2).elim)
    have H : (a,b) = (x,y) := show test (smashPoint X X a b) from
      h ▸ (show test (smashPoint X X x y) from rfl)
    exact .inl ⟨congrArg Prod.fst H.symm,congrArg Prod.snd H.symm⟩

/-- Test continuity after applying a quotient in one parameter, keeping
all other variables as compact probes. -/
lemma probe {A B Z : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Z]
    [UCompactlyGeneratedSpace.{0} A] {q : A → B} (hq : Topology.IsQuotientMap q)
    (K : CompHaus.{0}) (f : K → B → Z)
    (h : ∀ (L : CompHaus.{0}) (g : C(L,K)) (a : C(L,A)),
      Continuous (fun t => f (g t) (q (a t)))) (b : C(K,B)) :
    Continuous (fun t => f t (b t)) := by
  have c : Continuous (fun z : K × B => f z.1 z.2) := by
    have lc (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] : LocallyCompactSpace X := inferInstance
    let : LocallyCompactSpace K := lc K
    refine hq.continuous_lift_prod_right (Y := K) ?_
    let : UCompactlyGeneratedSpace.{0} (A × K) := compactlyGenerated_prod_compact K
    have d : Continuous (fun z : A × K => f z.2 (q z.1)) := by
      apply continuous_from_uCompactlyGeneratedSpace.{0}
      intro L l
      exact h L ⟨_,continuous_snd.comp l.continuous⟩ ⟨_,continuous_fst.comp l.continuous⟩
    exact d.comp continuous_swap
  exact c.comp (continuous_id.prodMk b.continuous)


local instance cgKT (A : Data.{0}) : UCompactlyGeneratedSpace.{0} (KT A) :=
  @compactlyGenerated_kification.{0} (Total A) instTopologicalSpaceProd
lemma unKT (A : Data.{0}) : Continuous (X := KT A) (Y := Total A) id :=
  @continuous_from_kification_id (Total A) instTopologicalSpaceProd

variable {V : BasedSpace.{0}} (D : Double V) (U : Double (sq V)) (e : E)
  (T : Double (D₂ D e))
abbrev flat (a b c : E) (x y : sq V) :=
  tag (wrData D U) (a,b,c) (smashPoint _ _ x y)
abbrev nest (a b c : E) (x y : sq V) :=
  tag T.data c (smashPoint (D₂ D e) (D₂ D e) (tag D.data a x) (tag D.data b y))

lemma flat_surj (u : (red (wrData D U)).space) :
    ∃ a b c x y, flat D U a b c x y = u := by
  obtain ⟨⟨⟨a,b,c⟩,w⟩,rfl⟩ := (label_quot (wrData D U)).surjective u
  obtain ⟨⟨x,y⟩,rfl⟩ := (SmashComparison.quot (sq V) (sq V)).surjective w
  exact ⟨a,b,c,x,y,rfl⟩

lemma nest_surj (u : (red T.data).space) :
    ∃ a b c x y, nest D e T a b c x y = u := by
  obtain ⟨⟨c,w⟩,rfl⟩ := (label_quot T.data).surjective u
  obtain ⟨⟨x,y⟩,rfl⟩ := (SmashComparison.quot (D₂ D e) (D₂ D e)).surjective w
  obtain ⟨⟨a,x⟩,rfl⟩ := (label_quot D.data).surjective x
  obtain ⟨⟨b,y⟩,rfl⟩ := (label_quot D.data).surjective y
  exact ⟨a,b,c,x,y,rfl⟩

open SmashComparison (kp quot q)
variable {Z : Type} [TopologicalSpace Z]
lemma unpack (A : Data.{0}) (f : (red A).space → Z)
    (h : ∀ (K : CompHaus.{0}) (a : C(K,A.E)) (x : C(K,A.W)),
      Continuous (fun t => f (tag A (a t) (x t)))) : Continuous f := by
  apply (label_quot A).continuous_iff.mpr
  apply continuous_from_uCompactlyGeneratedSpace.{0}
  intro K g
  have c := (unKT A).comp g.continuous
  exact h K ⟨_,continuous_fst.comp c⟩ ⟨_,continuous_snd.comp c⟩

lemma packed (A : Data.{0}) (L : CompHaus.{0}) (a : C(L,A.E)) (x : C(L,A.W)) :
    Continuous (fun t => tag A (a t) (x t)) :=
  (label_quot A).continuous.comp
    (@continuous_to_kification (Total A) instTopologicalSpaceProd L
      ⟨_,a.continuous.prodMk x.continuous⟩)

lemma smash_probe (Y : BasedSpace.{0}) (L : CompHaus.{0}) (x y : C(L,Y)) :
    Continuous (fun t => smashPoint Y Y (x t) (y t)) :=
  (quot Y Y).continuous.comp (@continuous_to_kification (Y × Y) instTopologicalSpaceProd L
    ⟨_,x.continuous.prodMk y.continuous⟩)

lemma unpack_pair (Y : BasedSpace.{0}) (K : CompHaus.{0}) (f : K → sq Y → Z)
    (h : ∀ (L : CompHaus.{0}) (g : C(L,K)) (x y : C(L,Y)),
      Continuous (fun t => f (g t) (smashPoint Y Y (x t) (y t)))) (b : C(K,sq Y)) :
    Continuous (fun t => f t (b t)) := by
  apply probe (quot Y Y) K f _ b
  intro L g p
  have c := (forgetK Y Y).map.hom.continuous.comp p.continuous
  exact h L g ⟨_,continuous_fst.comp c⟩ ⟨_,continuous_snd.comp c⟩

lemma unpack_tag (A : Data.{0}) (K : CompHaus.{0}) (f : K → (red A).space → Z)
    (h : ∀ (L : CompHaus.{0}) (g : C(L,K)) (a : C(L,A.E)) (x : C(L,A.W)),
      Continuous (fun t => f (g t) (tag A (a t) (x t)))) (b : C(K,(red A).space)) :
    Continuous (fun t => f t (b t)) := by
  apply probe (label_quot A) K f _ b
  intro L g p
  have c := (unKT A).comp p.continuous
  exact h L g ⟨_,continuous_fst.comp c⟩ ⟨_,continuous_snd.comp c⟩

lemma continuous_flat (f : (red (wrData D U)).space → (red T.data).space)
    (h : ∀ a b c x y, f (flat D U a b c x y) = nest D e T a b c x y) : Continuous f := by
  apply unpack
  intro K p w
  refine unpack_pair (sq V) K (fun t z => f (tag (wrData D U) (p t) z)) ?_ w
  intro L g x y
  let r : C(L,Triple) := p.comp g
  let a : C(L,E) := ⟨_,continuous_fst.comp r.continuous⟩
  let b : C(L,E) := ⟨_,continuous_fst.comp (continuous_snd.comp r.continuous)⟩
  let c : C(L,E) := ⟨_,continuous_snd.comp (continuous_snd.comp r.continuous)⟩
  change Continuous (fun t => f (flat D U (a t) (b t) (c t) (x t) (y t)))
  simp only [h]
  exact packed T.data L c ⟨_,smash_probe (D₂ D e) L
    ⟨_,packed D.data L a x⟩ ⟨_,packed D.data L b y⟩⟩

lemma continuous_nest (f : (red T.data).space → (red (wrData D U)).space)
    (h : ∀ a b c x y, f (nest D e T a b c x y) = flat D U a b c x y) : Continuous f := by
  apply unpack
  intro K c w
  refine unpack_pair (D₂ D e) K (fun t z => f (tag T.data (c t) z)) ?_ w
  intro L g x y
  refine unpack_tag D.data L (fun t z => f (tag T.data (c (g t))
    (smashPoint (D₂ D e) (D₂ D e) z (y t)))) ?_ x
  intro M i a u
  refine unpack_tag D.data M (fun t z => f (tag T.data (c (g (i t)))
    (smashPoint (D₂ D e) (D₂ D e) (tag D.data (a t) (u t)) z))) ?_ (y.comp i)
  intro N j b v
  change Continuous (fun t => f (nest D e T (a (j t)) (b t) (c (g (i (j t)))) (u (j t)) (v t)))
  simp only [h]
  exact packed (wrData D U) N
    ⟨_,(a.comp j).continuous.prodMk (b.continuous.prodMk (((c.comp g).comp i).comp j).continuous)⟩
    ⟨_,smash_probe (sq V) N (u.comp j) v⟩


lemma tag_iff (A : Data.{0}) (t s : A.E) (x y : A.W) :
    tag A t x = tag A s y ↔
      (∃ g : A.G, t = g • s ∧ x = g • y) ∨ (x = A.W.point ∧ y = A.W.point) := by
  refine ⟨tag_cases A,?_⟩
  rintro (⟨g,rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact congrArg (quotientPairMap (KB A)).map
      (Quotient.sound (s := MulAction.orbitRel A.G (Total A)) ⟨g,rfl⟩)
  · exact Quotient.sound (s := collapseSetoid (KB A))
      (.inr ⟨⟨(t,A.W.point),rfl,rfl⟩,⟨(s,A.W.point),rfl,rfl⟩⟩)

lemma tag_zero (A : Data.{0}) (t s : A.E) (x : A.W) :
    tag A t x = (orbitSpace A s).point ↔ x = A.W.point := by
  rw [show (orbitSpace A s).point = tag A s A.W.point from rfl,tag_iff]
  exact ⟨by rintro (⟨g,_,h⟩|⟨h,_⟩); exact h.trans (A.fixed g); exact h,
    fun h => .inr ⟨h,rfl⟩⟩

lemma smash_zero {Y : BasedSpace.{0}} (x y : Y) :
    smashPoint Y Y x y = (sq Y).point ↔ x = Y.point ∨ y = Y.point := by
  constructor
  · intro h
    rcases smash_cases (a := Y.point) (b := Y.point) h with h|h
    · exact .inl h.1
    · exact h.1
  · exact fun h => (collapse Y Y).mapsTo (x := (x,y)) h

lemma nest_zero (a b c : E) (x y : sq V) :
    nest D e T a b c x y = (D₂ T e).point ↔ x = (sq V).point ∨ y = (sq V).point := by
  unfold nest D₂
  rw [tag_zero]
  exact (smash_zero (Y := D₂ D e) _ _).trans (or_congr (tag_zero D.data a e x) (tag_zero D.data b e y))

lemma flat_zero (a b c : E) (x y : sq V) :
    flat D U a b c x y = (orbitSpace (wrData D U) (e,e,e)).point ↔
      x = (sq V).point ∨ y = (sq V).point := by
  unfold flat
  rw [tag_zero]
  exact smash_zero x y

lemma nested_action (g : Wr) (a b c : E) (x y : sq V) :
    let p := moveE D g (a,b,c)
    ∃ u v : sq V,
      (wrW D U).smul g (smashPoint _ _ x y) = smashPoint _ _ u v ∧
      nest D e T p.1 p.2.1 p.2.2 u v = nest D e T a b c x y := by
  have act (h : C₂) (t : E) (w : sq V) :
      tag D.data (D.ea.smul h t) (D.wa.smul h w) = tag D.data t w :=
    (tag_iff D.data _ _ _ _).mpr (.inl ⟨h,rfl,rfl⟩)
  rcases g with ⟨⟨i,j⟩,k⟩
  rcases splitC k with rfl|rfl
  · refine ⟨D.wa.smul i x,D.wa.smul j y,?_,?_⟩
    · exact (congrArg (inner D (i,j)) (row_one U _)).trans (inner_pair D _ _ _)
    · change nest D e T (D.ea.smul i a) (D.ea.smul j b) (D.ea.smul 1 c) _ _ = _
      unfold nest
      rw [act,act,eone]
  · refine ⟨D.wa.smul i y,D.wa.smul j x,?_,?_⟩
    · exact (congrArg (inner D (i,j)) (U.swap x y)).trans (inner_pair D _ _ _)
    · change nest D e T (D.ea.smul i b) (D.ea.smul j a) (D.ea.smul τ c) _ _ = _
      unfold nest
      rw [act,act]
      exact (tag_iff T.data _ _ _ _).mpr (.inl ⟨τ,sameE D T τ c,(T.swap _ _).symm⟩)

lemma same_flat {a b c l m r : E} {x y u v : sq V}
    (h : flat D U a b c x y = flat D U l m r u v) :
    nest D e T a b c x y = nest D e T l m r u v := by
  have z (h₁ : x = (sq V).point ∨ y = (sq V).point)
      (h₂ : u = (sq V).point ∨ v = (sq V).point) :
      nest D e T a b c x y = nest D e T l m r u v :=
    ((nest_zero D e T _ _ _ _ _).mpr h₁).trans ((nest_zero D e T _ _ _ _ _).mpr h₂).symm
  rcases tag_cases (wrData D U) h with ⟨g,hg,hw⟩|⟨hx,hu⟩
  · obtain ⟨i,j,he,hn⟩ := nested_action D U e T g l m r u v
    change (a,b,c) = moveE D g (l,m,r) at hg
    change smashPoint (sq V) (sq V) x y = (wrW D U).smul g (smashPoint _ _ u v) at hw
    rw [← hg] at hn
    rcases smash_cases (hw.trans he) with ⟨rfl,rfl⟩|⟨h₁,h₂⟩
    · exact hn
    · exact ((nest_zero D e T _ _ _ _ _).mpr h₁).trans
        (((nest_zero D e T _ _ _ _ _).mpr h₂).symm.trans hn)
  · exact z ((smash_zero _ _).mp hx) ((smash_zero _ _).mp hu)

lemma flat_inner {a b c l m : E} {x y u v : sq V}
    (h : tag D.data a x = tag D.data l u) (k : tag D.data b y = tag D.data m v) :
    flat D U a b c x y = flat D U l m c u v := by
  have z (h₁ : x = (sq V).point ∨ y = (sq V).point)
      (h₂ : u = (sq V).point ∨ v = (sq V).point) :
      flat D U a b c x y = flat D U l m c u v :=
    ((flat_zero D U c _ _ _ _ _).mpr h₁).trans ((flat_zero D U c _ _ _ _ _).mpr h₂).symm
  rcases tag_cases D.data h with ⟨i,rfl,rfl⟩|⟨hx,hu⟩
  · rcases tag_cases D.data k with ⟨j,rfl,rfl⟩|⟨hy,hv⟩
    · refine (tag_iff (wrData D U) _ _ _ _).mpr (.inl ⟨(⟨(i,j),1⟩ : Wr),?_,?_⟩)
      · exact Prod.ext rfl (Prod.ext rfl (eone D c).symm)
      · exact ((congrArg (inner D (i,j)) (row_one U _)).trans (inner_pair D _ _ _)).symm
    · exact z (.inr hy) (.inr hv)
  · exact z (.inl hx) (.inl hu)


lemma flat_match {a b l m : E} {x y u v : sq V} (c : E)
    (h : smashPoint (D₂ D e) (D₂ D e) (tag D.data a x) (tag D.data b y) =
      smashPoint (D₂ D e) (D₂ D e) (tag D.data l u) (tag D.data m v)) :
    flat D U a b c x y = flat D U l m c u v := by
  rcases smash_cases h with ⟨h,k⟩|⟨h,k⟩
  · exact flat_inner D U h k
  · have z (p q : E) (s t : sq V)
        (hz : tag D.data p s = (D₂ D e).point ∨ tag D.data q t = (D₂ D e).point) :
        flat D U p q c s t = (orbitSpace (wrData D U) (e,e,e)).point :=
      (flat_zero D U e _ _ _ _ _).mpr (hz.imp (tag_zero D.data p e s).mp (tag_zero D.data q e t).mp)
    exact (z _ _ _ _ h).trans (z _ _ _ _ k).symm

lemma same_nest {a b c l m r : E} {x y u v : sq V}
    (h : nest D e T a b c x y = nest D e T l m r u v) :
    flat D U a b c x y = flat D U l m r u v := by
  rcases tag_cases T.data h with ⟨g,hg,hw⟩|⟨hx,hu⟩
  · rcases splitC g with rfl|rfl
    · have eq : c = r := hg.trans (eone T r)
      rw [eq]
      exact flat_match D U e r (hw.trans (T.wa.one_smul _))
    · have hh := flat_match D U e c (hw.trans (T.swap _ _))
      refine hh.trans ((tag_iff (wrData D U) _ _ _ _).mpr (.inl ⟨(⟨1,τ⟩ : Wr),?_,?_⟩))
      · exact Prod.ext (eone D m).symm (Prod.ext (eone D l).symm (hg.trans (sameE D T τ r).symm))
      · exact ((inner_one D _).trans (U.swap u v)).symm
  · have hz := (tag_zero T.data c e _).mpr hx
    have hv := (tag_zero T.data r e _).mpr hu
    exact ((flat_zero D U e _ _ _ _ _).mpr ((nest_zero D e T _ _ _ _ _).mp hz)).trans
      ((flat_zero D U e _ _ _ _ _).mpr ((nest_zero D e T _ _ _ _ _).mp hv)).symm

/-- Both quotients use the compactly generated product before taking orbits. -/
lemma orbit_equivalence :
    ∃ F : orbitSpace (wrData D U) (e,e,e) ≃ₜ D₂ T e,
      ∀ a b c x y, F (flat D U a b c x y) = nest D e T a b c x y := by
  choose a b c x y ha using flat_surj D U
  choose l m r u v hl using nest_surj D e T
  let f := fun p => nest D e T (a p) (b p) (c p) (x p) (y p)
  let g := fun p => flat D U (l p) (m p) (r p) (u p) (v p)
  have hf : ∀ i j k s t, f (flat D U i j k s t) = nest D e T i j k s t :=
    fun _ _ _ _ _ => same_flat D U e T (ha _)
  have hg : ∀ i j k s t, g (nest D e T i j k s t) = flat D U i j k s t :=
    fun _ _ _ _ _ => same_nest D U e T (hl _)
  have h₁ : Function.LeftInverse g f := fun p => (hg _ _ _ _ _).trans (ha p)
  have h₂ : Function.RightInverse g f := fun p => (hf _ _ _ _ _).trans (hl p)
  exact ⟨⟨⟨f,g,h₁,h₂⟩,continuous_flat D U e T f hf,continuous_nest D U e T g hg⟩,hf⟩

end Quotients

section Bottom
open PowerLift
open P202Specs.UniversalCoefficientsCohomology P202.UniversalCoefficientsCohomology

/-- At degree zero every lifted chain is already a cycle. -/
lemma zero_inj (A : Data.{0}) : Function.Injective (pull (proj A) 0) := by
  intro u v
  obtain ⟨a,rfl⟩ := cycleClass_surjective k (DualC (borel A)) 0 u
  obtain ⟨b,rfl⟩ := cycleClass_surjective k (DualC (borel A)) 0 v
  change pull (proj A) 0 (cls a) = pull (proj A) 0 (cls b) → cls a = cls b
  rw [pre_cls,pre_cls,cls_eq,cls_eq]
  intro h y
  obtain ⟨x,hx⟩ := surj A 0 y.val
  have hx' : x ∈ Z (up A) 0 := by
    apply (cycle _).mpr
    have := ModuleCat.subsingleton_of_isZero
      (P202.RelativeSingularChains.ordinary_negative k k (up A) ((0 : ℕ)-1 : ℤ) (by norm_num)).1
    exact Subsingleton.elim _ _
  rw [← hx]
  exact h ⟨x,hx'⟩

lemma borel_low (A : Data.{0}) (d : ℕ) (hd : Bottom A d) (n : ℕ) (h : n < d) :
    Subsingleton (H (borel A) n) := by
  let := vanishing A d hd n h
  have sub : Subsingleton (H (up A) n) :=
    (P202.UniversalCoefficients.evaluation_bijective k (Cn (up A)) n).1.subsingleton
  have inj : Function.Injective (pull (proj A) n) := by
    by_cases hn : n = 0
    · subst n; exact zero_inj A
    exact proj_inj A n ⟨by omega,fun i hi => hd.2 _ (hi.trans h)⟩
  exact inj.subsingleton

lemma based_low (A : Data.{0}) (e : A.E) (r : Regular A) (d : ℕ) (hd : Bottom A d)
    (n : ℕ) (h : n < d) : Subsingleton (Class (orbitSpace A e) n) := by
  let := borel_low A d hd n h
  obtain ⟨p,q,_⟩ := sectionComparison A r n
  let := p.2.subsingleton
  let := q.1.subsingleton
  have eq : identify A e ≫ unidentify A e = 𝟙 _ := PairMap.ext _ _ rfl
  have inj : Function.Injective (pull (unidentify A e) n) := by
    apply Function.LeftInverse.injective (g := pull (identify A e) n)
    intro x
    rw [comp,eq]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      ((P202.CohomologyPairs.functoriality k k).2.2.1 _ _)) x
  exact inj.subsingleton

open SpaceBridge (smashPoint)

lemma comparison_pair {V : BasedSpace.{0}} (D : Double V) (U : Double (sq V)) (e : E)
    (T : Double (D₂ D e)) :
    ∃ (F : orbitSpace (wrData D U) (e,e,e) ≃ₜ D₂ T e) (p : KB (wrData D U) ⟶ pt (D₂ T e)),
      (∀ z, p.map z = F ((qp (KB (wrData D U))).map z)) ∧
      (∀ a b c x y, F (flat D U a b c x y) = nest D e T a b c x y) := by
  obtain ⟨F,hF⟩ := orbit_equivalence D U e T
  have hb : F (orbitSpace (wrData D U) (e,e,e)).point = (D₂ T e).point := by
    have hx := (flat_zero D U e e e e (sq V).point (sq V).point).mpr (.inl rfl)
    rw [← hx,hF]
    exact (nest_zero D e T _ _ _ _ _).mpr (.inl rfl)
  let f : BasedMap (orbitSpace (wrData D U) (e,e,e)) (D₂ T e) := ⟨⟨F,F.continuous⟩,hb⟩
  exact ⟨F,qp _ ≫ unidentify _ (e,e,e) ≫ pointed f,fun _ => rfl,hF⟩

end Bottom

section Lift
open UniversalSquares
open PowerLift (comp)
open SpaceBridge (smashPoint)

lemma double_first {n : ℕ} (hn : 0 < n) (D : Double (K n)) (e : E) :
    FirstDegree (D₂ D e) (n+n) ∧ Nonempty (Retraction (D₂ D e)) := by
  let : UCompactlyGeneratedSpace.{0} D.data.W := cgSq (K n)
  obtain ⟨h,r,_⟩ := UniversalSquares.lifts n hn D 0
  refine ⟨⟨fun i hi => (low_iff _ _).mpr (based_low D.data e r _ h i hi),?_⟩,
    PowerLift.orbitRet D.data r e⟩
  apply SmallGroup.of_dual
  have sm := ((K_first n).smash_product (K_first n) (K_ret n) (K_ret n)).small_coh
  have inj := (PowerLift.orbitRestriction D.data r _ h e).1
  have hc := sm.of_inj _ inj (map_zero _)
  exact hc.of_surj _ (evalEquiv (D₂ D e) (n+n)).surjective (map_zero _)

lemma outer_lift {n : ℕ} (hn : 0 < n) (D : Double (K n)) (e : E)
    (T : Double (D₂ D e)) (z : Class (D₂ D e) (n+n)) :
    ∃! v, BasedLift T e (n+n) z v := by
  obtain ⟨h,r⟩ := double_first hn D e
  obtain ⟨_,reg,ex⟩ := unique_lift T (by omega : 0 < n+n) h r z
  exact based_of_lifts T e (n+n) z reg ex

lemma kb_detect {A : Data.{0}} {d : ℕ} (h : Bottom A d) (t : A.E)
    (j : pt A.W ⟶ KB A) (hj : j ≫ forgetB A = fiber A t) :
    Function.Injective (pull j d) := by
  intro a b hab
  obtain ⟨x,rfl⟩ := (PowerLift.forgetBij A d).2 a
  obtain ⟨y,rfl⟩ := (PowerLift.forgetBij A d).2 b
  rw [comp,comp,hj] at hab
  rw [(PowerLift.restriction A d h t).1 hab]

lemma compare_wreath {n : ℕ} (hn : 0 < n) (D : Double (K n)) (U : Double (sq (K n)))
    (e : E) (T : Double (D₂ D e)) (q : KB (wrData D U) ⟶ pt (D₂ T e))
    (hq : ∀ a b c x y, q.map (π (wrData D U) ((a,b,c),smashPoint _ _ x y)) =
      nest D e T a b c x y)
    {x z v b} (hz : BasedLift D e n x z) (hv : BasedLift T e (n+n) z v)
    (hb : FourLift (wrData D U) n (Homeomorph.refl _) x b) :
    pull q _ v = pull (forgetB (wrData D U)) _ b := by
  let : UCompactlyGeneratedSpace.{0} D.data.W := cgSq (K n)
  let : UCompactlyGeneratedSpace.{0} (wrData D U).W := cgSq (sq (K n))
  let : UCompactlyGeneratedSpace.{0} T.data.W := cgSq (D₂ D e)
  have bot := (UniversalSquares.fourRestriction n hn x (wrData D U) (Homeomorph.refl _)
    (wreath D U).fourAction).1
  obtain ⟨j,hj,he⟩ := PowerLift.tagMap (wrData D U) (e,e,e)
  apply kb_detect bot (e,e,e) j hj
  let i := incl D.data e
  let m := SmashComparison.sm i i
  have eq : j ≫ q = pointed m ≫ pointed (incl T.data e) := by
    apply PairMap.ext
    apply TopCat.ext
    intro w
    obtain ⟨⟨u,v⟩,rfl⟩ := (SmashComparison.quot (sq (K n)) (sq (K n))).surjective w
    have ej : j.map (smashPoint _ _ u v) = π (wrData D U) ((e,e,e),smashPoint _ _ u v) :=
      congrArg (fun f : pt (wrData D U).W ⟶ borel (wrData D U) =>
        f.map (smashPoint _ _ u v)) hj
    exact (congrArg q.map ej).trans (hq e e e u v)
  rw [comp,comp,hj,eq,← comp]
  have hx := based_fiber D e hz
  have hy := PowerLift.productPull i i _ _ z z (based_fiber T e hv)
  obtain ⟨f,c,hf,hc,hb⟩ := hb
  have ec := (PowerLift.uniqueProduct (K_ret n) (K_ret n) n n x x).unique hc hx
  subst c
  have ef : pointed f = 𝟙 _ := PairMap.ext _ _ (TopCat.ext hf)
  have w := hb (e,e,e)
  rw [ef] at w
  have pid (P : Pair.{0}) (d : ℕ) (a : H P d) : pull (𝟙 P) d a = a :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      ((P202.CohomologyPairs.functoriality k k).2.2.1 P d)) a
  have r := retract_smash (K_ret n) (K_ret n)
  have u := (PowerLift.uniqueProduct r r (n+n) (n+n) (pull (pointed i) _ z) (pull (pointed i) _ z)).unique hy w
  exact u.trans (pid _ _ _)

theorem identification : IteratedPowerSpec.identification := by
  intro n hn D e T
  obtain ⟨U,_⟩ := UniversalSquares.models (sq (K n))
  obtain ⟨F,q,hq,hF⟩ := comparison_pair D U e T
  refine ⟨wreath D U,F,q,hq,hF,?_⟩
  intro x z hz
  obtain ⟨v,hv,uv⟩ := outer_lift hn D e T z
  refine ⟨v,⟨hv,fun b hb => compare_wreath hn D U e T q ?_ hz hv hb⟩,fun y hy => uv y hy.1⟩
  exact fun a b c u v => (hq _).trans (hF a b c u v)

end Lift

section Diagonal
open UniversalSquares SpaceBridge
open RealProjectiveSpec (RP)
open P202Specs.AlexanderWhitney (productSpace)
variable {V : BasedSpace.{0}} (U : Double (sq V)) (L : Transpose V)

lemma grid_diagonal (Y : TopCat.{0}) [UCompactlyGeneratedSpace.{0} Y] (r : C(Y,V)) :
    ∃ δ : twice Y ⟶ (borel (grid U L)).space, ∀ y s t,
      δ ((y,projection s),projection t) =
        π (grid U L) ((s,t),box (r y) (r y) (r y) (r y)) := by
  let d := fun y => box (r y) (r y) (r y) (r y)
  let p := RealProjective.sectionPoint
  let m := fun z : (Y × RP) × RP => π (grid U L) ((p z.1.2,p z.2),d z.1.1)
  have lift (t : E) : ∃ g : C₂, p (projection t) = U.ea.smul g t := by
    rcases (U.sheets t _).mp (RealProjective.section_eq (projection t)) with h|h
    · exact ⟨1,h.trans (eone U t).symm⟩
    · exact ⟨τ,h⟩
  have rule (y : Y) (s t : E) : m ((y,projection s),projection t) = π (grid U L) ((s,t),d y) := by
    obtain ⟨a,ha⟩ := lift s
    obtain ⟨b,hb⟩ := lift t
    apply Quotient.sound
    refine ⟨((a,b) : C₂ × C₂),Prod.ext (Prod.ext ha.symm hb.symm) ?_⟩
    change row U b (col U L a (d y)) = d y
    rcases splitC a with rfl|rfl <;> rcases splitC b with rfl|rfl <;>
      simp only [d,col_one,col_move,row_one,row_move]
  have h := PowerLift.contPoint V V r.continuous r.continuous
  have hd : Continuous d := PowerLift.contPoint (sq V) (sq V) h h
  let q := Prod.map (Prod.map (id : Y → Y) projection) projection
  have ho := RealProjective.covering.isOpenMap
  have hs := RealProjective.cov.1
  have hq : Topology.IsQuotientMap q :=
    ((IsOpenMap.id.prodMap ho).prodMap ho).isQuotientMap
      ((continuous_id.prodMap projection.hom.continuous).prodMap projection.hom.continuous)
      ((Function.surjective_id.prodMap hs).prodMap hs)
  have cm : Continuous m := by
    apply hq.continuous_iff.mpr
    exact ((proj (grid U L)).map.hom.continuous.comp
      (((continuous_snd.comp continuous_fst).prodMk continuous_snd).prodMk
        (hd.comp (continuous_fst.comp continuous_fst)))).congr
          (fun z => (rule z.1.1 z.1.2 z.2).symm)
  exact ⟨TopCat.ofHom ⟨m,cm⟩,rule⟩

lemma wreath_diagonal {n : ℕ} (hn : 0 < n) (D : Double (K n)) (A : Double (sq (K n)))
    (Y : TopCat.{0}) [UCompactlyGeneratedSpace.{0} Y] (r : C(Y,K n)) :
    ∃ δ : twice Y ⟶ (borel (wrData D A)).space,
      (∀ y s t, δ ((y,projection s),projection t) =
        π (wrData D A) ((s,s,t),box (r y) (r y) (r y) (r y))) ∧
      ∀ v : H (borel (wrData D A)) ((n+n)+(n+n)),
        hPullback k (interchange Y) _ (hPullback k δ _ (forget _ _ v)) =
          hPullback k δ _ (forget _ _ v) := by
  obtain ⟨f,hf,_⟩ := PowerLift.rearrangement.2 (K n) (K n)
  let T : Transpose (K n) := ⟨f,hf⟩
  obtain ⟨δ,hδ⟩ := grid_diagonal A T Y r
  obtain ⟨F,hF,_⟩ := restrict_wreath UniversalSquares.fourRestriction hn 0 D A T
  refine ⟨δ ≫ F.map,?_,?_⟩
  · intro y s t
    change F.map (δ ((y,projection s),projection t)) = _
    rw [hδ,hF]
  intro v
  obtain ⟨e⟩ := (inferInstance : Nonempty A.data.E)
  have bot := (UniversalSquares.fourRestriction n hn 0 _ _ (gridFour n A T)).1
  have inj := (PowerLift.restriction (grid A T) _ bot (e,e)).1
  have h := (K_first n).smash_product (K_first n) (K_ret n) (K_ret n)
  have ret := retract_smash (K_ret n) (K_ret n)
  have sm := (h.smash_product h ret ret).small_coh
  rw [abs_comp,← forget_natural]
  exact concrete_symmetry A T e inj sm Y δ r hδ (pull F _ v)

end Diagonal

section Expansion
open UniversalSquares
open RealProjectiveSpec (RP)
open P202Specs.AlexanderWhitney (productSpace)
open P202Specs.RealProjectiveRing (cupPower)
open P202.CupProduct (hPullback_homologyπ cocycleValue_pullback)
open SpaceBridge (smashPoint)

lemma generator_unique (S : Squares) (j : ℕ) :
    cupPower (S.μ.ring RP) S.u j = cupPower (μ.ring RP) RealProjective.xClass j := by
  have h := S.powers j
  obtain ⟨r,hr⟩ := (x_generates j).2 (cupPower (S.μ.ring RP) S.u j)
  rcases (by decide : ∀ a : k, a = 0 ∨ a = 1) r with rfl|rfl
  · simp only [zero_smul] at hr
    exact (zero_ne_one (h.1 (by simp only [zero_smul,one_smul,hr]))).elim
  · simp only [one_smul] at hr
    exact hr.symm

lemma power_comparison (S : Squares) {n : ℕ} (hn : 0 < n)
    {V Y : BasedSpace.{0}} [UCompactlyGeneratedSpace.{0} V] [UCompactlyGeneratedSpace.{0} Y]
    (B : Double V) (h : FirstDegree V n) (r : Nonempty (Retraction V))
    {x : Class V n} {b} (hb : Lifts B n x b) (f : BasedMap Y V)
    (δ : productSpace Y.space RP ⟶ (borel B.data).space) (hd : Diagonal B f δ) :
    hPullback k δ (n+n) (forget (borel B.data) (n+n) b) =
      polynomial S.μ S.u S.Sq Y.space n (hPullback k (pointed f).map n (forget (pt V) n x)) := by
  obtain ⟨q,hq,hdiag⟩ := collapse_borel B
  obtain ⟨a,c,ha,hc,he⟩ := identity_aux S.D B S.coherent S.aw hn h r x b hb q hq
  obtain ⟨d,hd'⟩ := cartesian_diagonal B f
  have eq : δ = d ≫ q.map := by
    apply TopCat.ext
    rintro ⟨y,u⟩
    obtain ⟨t,rfl⟩ := RealProjective.cov.1 u
    exact (hd y t).trans (hdiag f d hd' y t).symm
  have pe (z : Abs Y.space n) : polynomial S.μ S.u S.Sq Y.space n z =
      polynomial μ RealProjective.xClass S.Sq Y.space n z := by
    unfold polynomial
    simp only [generator_unique S]
  rw [eq,abs_comp,← hc,pe,← ha]
  unfold πc
  erw [hPullback_homologyπ,hPullback_homologyπ]
  apply UniversalSquares.expansion S.laws
  rw [cocycleValue_pullback,cocycleValue_pullback,pull_comp]
  exact diagonal_descent S.D S.coherent B f _ d hd' _ he

abbrev Rpoint (e : E) : BasedSpace.{0} := ⟨RP,projection e⟩
abbrev withRP (Y : BasedSpace.{0}) (e : E) := Spaces.product Y (Rpoint e)
def unpackRP (Y : BasedSpace.{0}) (e : E) : (withRP Y e).space ⟶ productSpace Y.space RP :=
  (forgetK Y (Rpoint e)).map

lemma based_diagonal {V Y : BasedSpace.{0}} [UCompactlyGeneratedSpace.{0} Y]
    (B : Double V) (e : E) (f : BasedMap Y V) :
    ∃ (g : BasedMap (withRP Y e) (D₂ B e)) (j : (withRP Y e).space ⟶ (KB B.data).space),
      (∀ p, g p = (PowerLift.qp (KB B.data)).map (j p)) ∧
      (∀ y t, j (y,projection t) = π B.data (t,smashPoint V V (f y) (f y))) ∧
      ∀ y t, g (y,projection t) = tag B.data t (smashPoint V V (f y) (f y)) := by
  obtain ⟨q,_,hdiag⟩ := collapse_borel B
  obtain ⟨d,hd⟩ := cartesian_diagonal B f
  let δ := d ≫ q.map
  have hδ := hdiag f d hd
  let m : (withRP Y e).space → (KB B.data).space := fun p => δ (unpackRP Y e p)
  have c : Continuous m := by
    let : UCompactlyGeneratedSpace.{0} (withRP Y e) := SmashComparison.cg Y (Rpoint e)
    apply continuous_from_uCompactlyGeneratedSpace.{0}
    intro K p
    let : UCompactlyGeneratedSpace.{0} E := by
      apply uCompactlyGeneratedSpace_of_isClosed
      intro s hs
      rw [isClosed_coinduced,isClosed_sigma_iff]
      intro n
      exact hs (CompHaus.of (P202Specs.SpheresDisks.sphere n)) (RealProjectiveSpec.stage n)
    have hproj := RealProjective.covering.isOpenMap.isQuotientMap
      projection.hom.continuous RealProjective.cov.1
    have hp := (forgetK Y (Rpoint e)).map.hom.continuous.comp p.continuous
    refine probe hproj K (fun t u => m ((p t).1,u)) ?_ ⟨_,continuous_snd.comp hp⟩
    intro L l a
    let w : C(L,V) := ⟨_,f.hom.continuous.comp ((continuous_fst.comp hp).comp l.continuous)⟩
    have cs := smash_probe V L w w
    let : UCompactlyGeneratedSpace.{0} L := PowerLift.cgProbe L
    have ct := PowerLift.toKT B.data (f := fun t : L => (a t,smashPoint _ _ (w t) (w t)))
      (a.continuous.prodMk cs)
    exact ((PowerLift.kquot B.data).continuous.comp ct).congr
      (fun t => (hδ (p (l t)).1 (a t)).symm)
  have fix : (PowerLift.qp (KB B.data)).map (m (withRP Y e).point) = (D₂ B e).point := by
    change (PowerLift.qp (KB B.data)).map (δ (Y.point,projection e)) = _
    rw [hδ,f.point_eq]
    rfl
  exact ⟨⟨⟨_,(PowerLift.qp _).map.hom.continuous.comp c⟩,fix⟩,TopCat.ofHom (X := (withRP Y e).space) (Y := (KB B.data).space) ⟨m,c⟩,fun _ => rfl,hδ,
    fun y t => congrArg (PowerLift.qp (KB B.data)).map (hδ y t)⟩


def addRP {Y V : TopCat.{0}} (f : Y ⟶ V) : productSpace Y RP ⟶ productSpace V RP :=
  TopCat.ofHom ⟨Prod.map f id,f.hom.continuous.prodMap continuous_id⟩

lemma power_natural (S : Squares) {Y V : TopCat.{0}} (f : Y ⟶ V) (n : ℕ)
    (x : Abs V n) :
    hPullback k (addRP f) (n+n) (polynomial S.μ S.u S.Sq V n x) =
      polynomial S.μ S.u S.Sq Y n (hPullback k f n x) := by
  have cast_nat {a b : ℕ} (h : a = b) (v : Abs (productSpace V RP) a) :
      hPullback k (addRP f) b
        (regrade (fun i => JointGeometry.Homology.Specs.HC k (productSpace V RP) i) h v) =
      regrade (fun i => JointGeometry.Homology.Specs.HC k (productSpace Y RP) i) h
        (hPullback k (addRP f) a v) := by subst b; rfl
  unfold polynomial
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [cast_nat]
  apply congrArg
  let p := n+i.val
  let q := n-i.val
  let u := cupPower (S.μ.ring RP) S.u q
  have sqnat : S.Sq Y n i.val (hPullback k f n x) = hPullback k f p (S.Sq V n i.val x) :=
    S.laws.absolute_natural f n i.val x
  rw [sqnat]
  have e := P202.CupProduct.represented_product_natural k (fun T => (μ.ring T).product)
    (fun T => (μ.ring T).represents) (addRP f) p q
    (hPullback k (fstMap V RP) p (S.Sq V n i.val x)) (hPullback k (sndMap V RP) q u)
  have eq : addRP f ≫ fstMap V RP = fstMap Y RP ≫ f := rfl
  rw [← abs_comp,← abs_comp,eq,abs_comp (fstMap Y RP) f] at e
  exact e

open P202Specs.CohomologyPairs (ordinaryCochainFunctor)
lemma detects {Y Z : TopCat.{0}} (f : Y ⟶ Z) (i : Function.Injective f)
    (h : ∀ (K : CompHaus.{0}) (a : C(K,Z)), ∃ b : C(K,Y), ∀ t, f (b t) = a t)
    (n : ℕ) : Function.Injective (hPullback k f n) := by
  have : IsIso (TopCat.toSSet.map f) := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro m
    apply (CategoryTheory.isIso_iff_bijective _).mpr
    constructor
    · intro a b e
      apply (Y.toSSetObjEquiv m).injective
      exact ContinuousMap.ext fun t => i (congrArg (fun c => Z.toSSetObjEquiv m c t) e)
    · intro a
      let T := Convexity.StdSimplex ℝ (Fin (m.unop.len+1))
      let : T2Space T := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
      obtain ⟨b,hb⟩ := h (CompHaus.of T) (Z.toSSetObjEquiv m a)
      refine ⟨(Y.toSSetObjEquiv m).symm b,?_⟩
      apply (Z.toSSetObjEquiv m).injective
      ext t
      change f (Y.toSSetObjEquiv m ((Y.toSSetObjEquiv m).symm b) t) = _
      rw [Equiv.apply_symm_apply]
      exact hb t
  have : IsIso ((P202Specs.SingularChains.ordinaryFunctor k k).map f) := by
    unfold P202Specs.SingularChains.ordinaryFunctor P202Specs.SingularChains.chainFunctor
    simp only [Functor.comp_map]
    infer_instance
  have : IsIso ((ordinaryCochainFunctor k k).map f.op) :=
    (P202Specs.CohomologyPairs.dualComplexFunctor k k (ComplexShape.down ℤ)).map_isIso
      ((P202Specs.SingularChains.ordinaryFunctor k k).map f).op
  have iso : IsIso (HomologicalComplex.homologyMap ((ordinaryCochainFunctor k k).map f.op) (n : ℤ)) := by infer_instance
  exact ((ConcreteCategory.isIso_iff_bijective _).mp iso).1

lemma unpack_detect (Y : BasedSpace.{0}) (e : E) (n : ℕ) :
    Function.Injective (hPullback k (unpackRP Y e) n) ∧
    Function.Injective (hPullback k (addRP (unpackRP Y e)) n) := by
  constructor
  · refine detects _ (fun _ _ h => h) ?_ _
    intro L a
    let : UCompactlyGeneratedSpace.{0} L := PowerLift.cgProbe L
    exact ⟨⟨_,SmashComparison.toK (X := Y) (Y := Rpoint e) (f := a) a.continuous⟩,fun _ => rfl⟩
  · refine detects _ (fun _ _ h => h) ?_ _
    intro L a
    let : UCompactlyGeneratedSpace.{0} L := PowerLift.cgProbe L
    have c := SmashComparison.toK (X := Y) (Y := Rpoint e) (f := fun t => (a t).1)
      (continuous_fst.comp a.continuous)
    exact ⟨⟨_,c.prodMk (continuous_snd.comp a.continuous)⟩,fun _ => rfl⟩


lemma diagonal_power (S : Squares) {n : ℕ} (hn : 0 < n)
    {V Y : BasedSpace.{0}} [UCompactlyGeneratedSpace.{0} V] [UCompactlyGeneratedSpace.{0} Y]
    (B : Double V) (e : E) (h : FirstDegree V n) (r : Nonempty (Retraction V))
    {x : Class V n} {z} (hz : BasedLift B e n x z) (f : BasedMap Y V) :
    ∃ g : BasedMap (withRP Y e) (D₂ B e),
      (∀ y t, g (y,projection t) = tag B.data t (smashPoint V V (f y) (f y))) ∧
      hPullback k (pointed g).map (n+n) (forget (pt (D₂ B e)) (n+n) z) =
        hPullback k (unpackRP Y e) (n+n) (polynomial S.μ S.u S.Sq Y.space n
          (hPullback k (pointed f).map n (forget (pt V) n x))) := by
  obtain ⟨g,j,hg,hj,h⟩ := based_diagonal B e f
  refine ⟨g,h,?_⟩
  obtain ⟨b,q,hb,hq,he⟩ := hz
  obtain ⟨t,_,hd⟩ := collapse_borel B
  obtain ⟨d,hδ⟩ := cartesian_diagonal B f
  have diag := hd f d hδ
  have eq : unpackRP Y e ≫ d ≫ t.map = j ≫ (forgetB B.data).map := by
    apply TopCat.ext
    rintro ⟨y,u⟩
    obtain ⟨s,rfl⟩ := RealProjective.cov.1 u
    exact (diag y s).trans (hj y s).symm
  have eq' : (pointed g).map = j ≫ q.map := by
    rw [hq]
    exact TopCat.ext hg
  rw [← power_comparison S hn B ‹FirstDegree V n› r hb f _ diag,← abs_comp,eq,abs_comp,
    ← forget_natural (forgetB B.data) b,← he,forget_natural q z,eq',abs_comp]


abbrev twoRP (Y : BasedSpace.{0}) (e : E) := withRP (withRP Y e) e
def unroll (Y : BasedSpace.{0}) (e : E) : (twoRP Y e).space ⟶ twice Y.space :=
  unpackRP (withRP Y e) e ≫ addRP (unpackRP Y e)

lemma diagonal_k {Y V : BasedSpace.{0}} (e : E) (f : BasedMap Y V)
    (D : Double V) (A : Double (sq V)) (δ : twice Y.space ⟶ (borel (wrData D A)).space)
    (hd : ∀ y s t, δ ((y,projection s),projection t) =
        π (wrData D A) ((s,s,t),box (f y) (f y) (f y) (f y))) :
    ∃ j : (twoRP Y e).space ⟶ (KB (wrData D A)).space,
      j ≫ (forgetB (wrData D A)).map = unroll Y e ≫ δ := by
  let m : (twoRP Y e).space → (KB (wrData D A)).space := fun z => δ (unroll Y e z)
  have c : Continuous m := by
    let : UCompactlyGeneratedSpace.{0} (twoRP Y e) := SmashComparison.cg _ _
    let : UCompactlyGeneratedSpace.{0} E := by
      apply uCompactlyGeneratedSpace_of_isClosed
      intro s hs
      rw [isClosed_coinduced,isClosed_sigma_iff]
      intro n
      exact hs (CompHaus.of (P202Specs.SpheresDisks.sphere n)) (RealProjectiveSpec.stage n)
    have hproj := RealProjective.covering.isOpenMap.isQuotientMap
      projection.hom.continuous RealProjective.cov.1
    apply continuous_from_uCompactlyGeneratedSpace.{0}
    intro K p
    have hp := (unroll Y e).hom.continuous.comp p.continuous
    have h₁ := continuous_fst.comp (continuous_fst.comp hp)
    have h₂ := continuous_snd.comp (continuous_fst.comp hp)
    have h₃ := continuous_snd.comp hp
    refine probe hproj K (fun t u => m ((p t).1,u)) ?_ ⟨_,h₃⟩
    intro L l b
    refine probe hproj L (fun t u => m (((p (l t)).1.1,u),projection (b t))) ?_
      ⟨_,h₂.comp l.continuous⟩
    intro M i a
    let w : C(M,V) := ⟨_,f.hom.continuous.comp ((h₁.comp l.continuous).comp i.continuous)⟩
    let v : C(M,sq V) := ⟨_,smash_probe V M w w⟩
    let : UCompactlyGeneratedSpace.{0} M := PowerLift.cgProbe M
    have ct := PowerLift.toKT (wrData D A) (f := fun t : M =>
        ((a t,a t,b (i t)),smashPoint _ _ (v t) (v t)))
      ((a.continuous.prodMk (a.continuous.prodMk (b.comp i).continuous)).prodMk
        (smash_probe (sq V) M v v))
    exact ((PowerLift.kquot _).continuous.comp ct).congr
      (fun t => (hd (p (l (i t))).1.1 (a t) (b (i t))).symm)
  exact ⟨TopCat.ofHom (X := (twoRP Y e).space) (Y := (KB (wrData D A)).space) ⟨m,c⟩,rfl⟩

def iterated (S : Squares) (Y : TopCat.{0}) (n : ℕ) (x : Abs Y n) :=
  polynomial S.μ S.u S.Sq (productSpace Y RP) (n+n) (polynomial S.μ S.u S.Sq Y n x)

lemma iterated_expansion (S : Squares) {n : ℕ} (hn : 0 < n)
    {Y : BasedSpace.{0}} [UCompactlyGeneratedSpace.{0} Y] (f : BasedMap Y (K n))
    (D : Double (K n)) (e : E) (T : Double (D₂ D e))
    {x z v} (hz : BasedLift D e n x z) (hv : BasedLift T e (n+n) z v) :
    ∃ g : BasedMap (twoRP Y e) (D₂ T e),
      (∀ y s t, g ((y,projection s),projection t) =
        nest D e T s s t (smashPoint _ _ (f y) (f y)) (smashPoint _ _ (f y) (f y))) ∧
      hPullback k (pointed g).map ((n+n)+(n+n)) (forget (pt (D₂ T e)) ((n+n)+(n+n)) v) =
        hPullback k (unroll Y e) ((n+n)+(n+n)) (iterated S Y.space n
          (hPullback k (pointed f).map n (forget (pt (K n)) n x))) := by
  obtain ⟨W⟩ := EMLetters.cells k n
  obtain ⟨t,⟨ht,_⟩,_⟩ := cwComparison (K n) W
  let : UCompactlyGeneratedSpace.{0} (K n) :=
    (basedCW_isCGWH (BasedCW.mk (K n) W.val.hausdorff t ht)).1
  let : UCompactlyGeneratedSpace.{0} (KT D.data) := cgKT D.data
  let : UCompactlyGeneratedSpace.{0} (D₂ D e) :=
    uCompactlyGeneratedSpace_of_coinduced (label_quot D.data).continuous (label_quot D.data).eq_coinduced
  let : UCompactlyGeneratedSpace.{0} (withRP Y e) := SmashComparison.cg _ _
  obtain ⟨i,hi,ei⟩ := diagonal_power S hn D e (K_first n) (K_ret n) hz f
  obtain ⟨bottom,r⟩ := double_first hn D e
  obtain ⟨g,hg,eg⟩ := diagonal_power S (by omega : 0 < n+n) T e bottom r hv i
  refine ⟨g,?_,?_⟩
  · intro y s t
    rw [hg,hi]
  · unfold iterated unroll
    rw [abs_comp,power_natural,← ei]
    exact eg


lemma represented_symmetry (S : Squares) {n : ℕ} (hn : 0 < n)
    {Y : BasedSpace.{0}} [UCompactlyGeneratedSpace.{0} Y] (f : BasedMap Y (K n))
    (x : Class (K n) n) :
    let w := iterated S Y.space n (hPullback k (pointed f).map n (forget (pt (K n)) n x))
    hPullback k (interchange Y.space) ((n+n)+(n+n)) w = w := by
  obtain ⟨D,_⟩ := UniversalSquares.models (K n)
  obtain ⟨A,_⟩ := UniversalSquares.models (sq (K n))
  obtain ⟨e⟩ := (inferInstance : Nonempty D.data.E)
  obtain ⟨T,_⟩ := UniversalSquares.models (D₂ D e)
  obtain ⟨z,hz,_⟩ := UniversalSquares.based n hn D e x
  obtain ⟨v,hv,_⟩ := outer_lift hn D e T z
  obtain ⟨F,q,hq,hF⟩ := comparison_pair D A e T
  obtain ⟨b,hb,_⟩ := (UniversalSquares.fourRestriction n hn x (wrData D A)
    (Homeomorph.refl _) (wreath D A).fourAction).2.1
  have cmp := compare_wreath hn D A e T q (fun a b c u w =>
    (hq _).trans (hF a b c u w)) hz hv hb
  obtain ⟨δ,hδ,inv⟩ := wreath_diagonal hn D A Y.space f.hom
  obtain ⟨j,hj⟩ := diagonal_k e f D A δ hδ
  obtain ⟨g,hg,eg⟩ := iterated_expansion S hn f D e T hz hv
  have eq : j ≫ q.map = (pointed g).map := by
    apply TopCat.ext
    rintro ⟨⟨y,s⟩,t⟩
    obtain ⟨s,rfl⟩ := RealProjective.cov.1 s
    obtain ⟨t,rfl⟩ := RealProjective.cov.1 t
    have ej : j ((y,projection s),projection t) =
        π (wrData D A) ((s,s,t),box (f y) (f y) (f y) (f y)) :=
      (congrArg (fun u : (twoRP Y e).space ⟶ (borel (wrData D A)).space =>
        u ((y,projection s),projection t)) hj).trans (hδ y s t)
    exact (congrArg q.map ej).trans ((hq _).trans ((hF s s t _ _).trans (hg y s t).symm))
  intro w
  let d := (n+n)+(n+n)
  have he : w = hPullback k δ d (forget _ d b) := by
    have inj : Function.Injective (hPullback k (unroll Y e) d) := by
      intro a c h
      unfold unroll at h
      rw [abs_comp,abs_comp] at h
      exact (unpack_detect Y e d).2 ((unpack_detect (withRP Y e) e d).1 h)
    apply inj
    rw [← abs_comp,hj.symm,abs_comp,← forget_natural (forgetB (wrData D A)) b,
      ← cmp,forget_natural q v,← abs_comp,eq]
    exact eg.symm
  rw [he]
  exact inv b

end Expansion

section General
open UniversalSquares
open RealProjectiveSpec (RP)
open P202Specs.AlexanderWhitney (productSpace)
open P202Specs.CohomologyPairs (cochainSequence)
open P202Specs.RealProjectiveHomology (projective)

lemma forget_surj (Y : BasedSpace.{0}) {n : ℕ} (hn : 0 < n) :
    Function.Surjective (forget (pt Y) n) := by
  let P := pt Y
  have small : ∀ a : Abs (projective 0) n, a = 0 :=
    P202.Cohomology.RealProjectiveRing.pointCohomology.2 n hn
  let r : projective 0 ⟶ P.sub := TopCat.ofHom ⟨fun _ => ⟨Y.point,rfl⟩,continuous_const⟩
  let u : projective 0 := P202.Homology.RealProjectiveHomology.zeroHomeomorph.symm PUnit.unit
  let s : P.sub ⟶ projective 0 := TopCat.ofHom ⟨fun _ => u,continuous_const⟩
  have eq : s ≫ r = 𝟙 _ := by
    apply TopCat.ext
    intro x
    exact Subtype.ext (show Y.point = x.val from (show x.val = Y.point from x.property).symm)
  have van (x : Abs P.sub n) : x = 0 := by
    have id : hPullback k (𝟙 P.sub) n x = x :=
      congrArg (fun h : Abs P.sub n ⟶ Abs P.sub n => h x)
        ((P202Specs.CohomologyPairs.ordinaryCohomologyFunctor k k (n : ℤ)).map_id (Opposite.op P.sub))
    rw [← id,← eq,abs_comp,small (hPullback k r n x),map_zero]
  have h := (P202.ChainLES.exactness _ (P202.CohomologyPairs.short_exact k k P)).1 (n : ℤ)
  have ex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (h.exact 0 (by decide))
  intro a
  exact (ex a).mp (van _)

lemma cw_symmetry (S : Squares) {n : ℕ} (hn : 0 < n)
    (Y : BasedSpace.{0}) (hy : Nonempty (Spaces.basedCells Y)) (x : Abs Y.space n) :
    hPullback k (interchange Y.space) _ (iterated S Y.space n x) = iterated S Y.space n x := by
  obtain ⟨a,rfl⟩ := forget_surj Y hn x
  obtain ⟨b,rfl⟩ := (S.M.rel (pt Y)).coh n |>.surjective a
  obtain ⟨u,hu,_⟩ := S.represents k n Y hy
  obtain ⟨c,rfl⟩ := u.surjective b
  obtain ⟨f,rfl⟩ := Quotient.mk_surjective c
  obtain ⟨C⟩ := hy
  obtain ⟨t,⟨ht,_⟩,_⟩ := cwComparison Y C
  let : UCompactlyGeneratedSpace.{0} Y :=
    (basedCW_isCGWH (BasedCW.mk Y C.val.hausdorff t ht)).1
  have eq : (S.M.rel (pt Y)).coh n (u (CofiberSpec.cls f)) =
      pull (pointed f) n (fundamental S.ι S.M n) := by
    rw [hu]
    exact (S.M.pair (pointed f) n).2.2 (S.ι k n)
  have h := represented_symmetry S hn f (fundamental S.ι S.M n)
  rw [← forget_natural,← eq] at h
  exact h

abbrev realization (X : TopCat.{0}) := SSet.toTop.obj (TopCat.toSSet.obj X)
abbrev eps (X : TopCat.{0}) := sSetTopAdj.counit.app X

lemma extend_lift {X Y : TopCat.{0}} (f : X ⟶ Y)
    (g : realization Y ⟶ X) (h : g ≫ f = eps Y) :
    ∃ l : realization (productSpace Y RP) ⟶ productSpace X RP,
      l ≫ addRP f = eps (productSpace Y RP) := by
  let a := SSet.toTop.map (TopCat.toSSet.map (fstMap Y RP)) ≫ g
  let b := eps (productSpace Y RP) ≫ sndMap Y RP
  have ha : a ≫ f = eps (productSpace Y RP) ≫ fstMap Y RP := by
    unfold a
    rw [Category.assoc,h]
    exact sSetTopAdj.counit.naturality _
  refine ⟨TopCat.ofHom ⟨fun z => (a z,b z),a.hom.continuous.prodMk b.hom.continuous⟩,?_⟩
  exact TopCat.ext fun z => Prod.ext (congrArg (fun u : realization (productSpace Y RP) ⟶ Y =>
    u z) ha) rfl

lemma eps_inj (Y : TopCat.{0}) (n : ℕ) : Function.Injective (hPullback k (eps Y) n) := by
  let F := TopCat.toSSet
  let s : SplitEpi (F.map (eps Y)) := ⟨sSetTopAdj.unit.app (F.obj Y),
    sSetTopAdj.right_triangle_components Y⟩
  have : IsSplitEpi (TopCat.toSSet.map (eps Y)) := ⟨⟨s⟩⟩
  have : IsSplitEpi ((P202Specs.SingularChains.ordinaryFunctor k k).map (eps Y)) := by
    unfold P202Specs.SingularChains.ordinaryFunctor P202Specs.SingularChains.chainFunctor
    simp only [Functor.comp_map]
    infer_instance
  have : IsSplitMono ((P202Specs.CohomologyPairs.ordinaryCochainFunctor k k).map (eps Y).op) := by
    change IsSplitMono ((P202Specs.CohomologyPairs.dualComplexFunctor k k
      (ComplexShape.down ℤ)).map ((P202Specs.SingularChains.ordinaryFunctor k k).map (eps Y)).op)
    infer_instance
  let G := HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℤ) (n : ℤ)
  exact (ModuleCat.mono_iff_injective (G.map
    ((P202Specs.CohomologyPairs.ordinaryCochainFunctor k k).map (eps Y).op))).mp inferInstance


lemma canonical (S : Squares) (X : TopCat.{0}) (n : ℕ) (x : Abs X n) :
    polynomial S.μ S.u S.Sq X n x = polynomial μ RealProjective.xClass S.Sq X n x := by
  unfold polynomial
  simp only [generator_unique S]

attribute [local instance] UniversalSquares.graded
lemma power_zero (S : Squares) (X : TopCat.{0}) (x : Abs X 0) :
    polynomial S.μ S.u S.Sq X 0 x = hPullback k (fstMap X RP) 0 x := by
  rw [canonical]
  apply DirectSum.of_injective (β := P202Specs.CupProduct.H k (productSpace X RP)) 0
  have h := polynomial_star S.laws x
  rw [Fin.sum_univ_one] at h
  simp only [Fin.val_zero,
    Nat.sub_zero,pow_zero,mul_one,S.laws.absolute_zero,LinearMap.id_apply] at h
  exact h

lemma iterated_nat (S : Squares) {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) (x : Abs Y n) :
    hPullback k (addRP (addRP f)) ((n+n)+(n+n)) (iterated S Y n x) =
      iterated S X n (hPullback k f n x) := by
  unfold iterated
  rw [power_natural,power_natural]

theorem symmetry : IteratedPowerSpec.symmetry := by
  intro S X n x
  change hPullback k (interchange X) _ (iterated S X n x) = iterated S X n x
  by_cases h : Nonempty X
  · by_cases hn : n = 0
    · subst n
      change hPullback k (interchange X) 0
        (polynomial S.μ S.u S.Sq _ 0 (polynomial S.μ S.u S.Sq X 0 x)) = _
      unfold iterated
      simp only [Nat.add_zero,power_zero,← abs_comp]
      rfl
    obtain ⟨p⟩ := h
    let V : BasedSpace.{0} := ⟨X,p⟩
    obtain ⟨_,hy,f,hf,_⟩ := Cellular.basedApproximation V
    obtain ⟨g,hg⟩ := extend_lift (eps X) (𝟙 _) (Category.id_comp _)
    obtain ⟨l,hl⟩ := extend_lift (addRP (eps X)) g hg
    have hl' : l ≫ addRP (addRP (eps X)) = eps (twice X) := hl
    apply eps_inj (twice X)
    rw [← hl',abs_comp,abs_comp]
    apply congrArg
    have eq : addRP (addRP (eps X)) ≫ interchange X =
        interchange (realization X) ≫ addRP (addRP (eps X)) := rfl
    refine (abs_comp (addRP (addRP (eps X))) (interchange X) (iterated S X n x)).symm.trans ?_
    rw [eq]
    refine (abs_comp (interchange (realization X)) (addRP (addRP (eps X))) (iterated S X n x)).trans ?_
    have en := iterated_nat S (eps X) n x
    exact (congrArg (hPullback k (interchange (realization X)) _) en).trans
      ((cw_symmetry S (Nat.pos_of_ne_zero hn) _ hy _).trans en.symm)
  · have eq : interchange X = 𝟙 _ := TopCat.ext fun z => (h ⟨z.1.1⟩).elim
    rw [eq]
    exact congrArg (fun a : Abs (twice X) ((n+n)+(n+n)) ⟶ Abs (twice X) ((n+n)+(n+n)) =>
      a (iterated S X n x)) ((P202Specs.CohomologyPairs.ordinaryCohomologyFunctor k k
        (((n+n)+(n+n) : ℕ) : ℤ)).map_id (Opposite.op (twice X)))

end General

section Algebra
set_option maxHeartbeats 200000
open UniversalSquares
open RealProjectiveSpec (RP)
open P202Specs.AlexanderWhitney (productSpace Diagonal)
open P202Specs.CupProduct (HStar)
open P202Specs.GoodPairQuotient (emptyPair)
open P202Specs.RealProjectiveRing (cupPower)
open Top03Specs.AbsoluteProductAlgebra
open scoped DirectSum TensorProduct
open private Top03.Products.crossTotal_pure from MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.AbsoluteProductAlgebra
attribute [local instance] UniversalSquares.graded
abbrev Star (X : TopCat.{0}) := HStar k X
abbrev gen (q : ℕ) := cupPower (μ.ring RP) RealProjective.xClass q
def coord (q : ℕ) : Abs RP q ≃ₗ[k] k :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton k (Abs RP q) (gen q)) (x_generates q)).symm

lemma coord_gen (q : ℕ) : coord q (gen q) = 1 := by
  apply (coord q).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact (one_smul k (gen q)).symm

lemma RP_finite (q : ℕ) : FiniteDimensional k (relativeHomology k k (emptyPair RP) q) := by
  let P := emptyPair RP
  let e := (emptyCohomology k RP q).trans (coord q)
  let u := LinearEquiv.ofBijective _ (P202.UniversalCoefficients.evaluation_bijective k
    (P202Specs.RelativeSingularChains.ordinary k k P) (q : ℤ))
  have : FiniteDimensional k (Module.Dual k (relativeHomology k k P q)) :=
    Module.Finite.of_surjective (e.symm.trans u).toLinearMap (e.symm.trans u).surjective
  exact Module.Finite.of_injective (Module.Dual.eval k _) (Module.eval_apply_injective k)

abbrev prodRP (X : TopCat.{0}) := productSpace X RP

local instance algStar (X : TopCat.{0}) : DirectSum.GAlgebra k (P202Specs.CupProduct.H k X) := (μ.ring X).algebra
lemma cross_bij (X : TopCat.{0}) : Function.Bijective (crossTotal k X RP) := by
  obtain ⟨A,e,h,_⟩ := (Top03.Products.relativeCohomologyKunneth k).2.2 X RP (.inr RP_finite)
  let := A.gradedRing
  let := A.algebra
  rw [← h]
  exact e.bijective

def splitRP (X : TopCat.{0}) : Star (prodRP X) ≃ₗ[k] Total k X RP :=
  (LinearEquiv.ofBijective _ (cross_bij X)).symm

def pb {X Y : TopCat.{0}} (f : X ⟶ Y) : Star Y →+* Star X := (μ.pullback f).toRingHom
lemma pb_of {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) (x : Abs Y n) :
    pb f (starOf Y n x) = starOf X n (hPullback k f n x) := μ.pullback_homogeneous f n x

abbrev base (X : TopCat.{0}) := pb (fstMap X RP)
abbrev param (X : TopCat.{0}) := pb (sndMap X RP) (starOf RP 1 RealProjective.xClass)

lemma split_pure (X : TopCat.{0}) (p q : ℕ) (x : Abs X p) :
    splitRP X (base X (starOf X p x) * param X ^ q) =
      Top03Specs.AbsoluteProductAlgebra.pure k X RP p q x (gen q) := by
  apply (splitRP X).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change _ = crossTotal k X RP _
  rw [Top03.Products.crossTotal_pure,Top03.Products.absoluteCross_cup]
  have eq : param X ^ q = pb (sndMap X RP) (starOf RP q (gen q)) := by
    unfold param
    rw [← map_pow]
    exact congrArg _ (P202.Cohomology.RealProjectiveRing.cupPower_homogeneous RP (μ.ring RP) _ _)
  unfold base
  rw [eq,pb_of,pb_of,← star_mul]
  rfl

def componentEval (X : TopCat.{0}) (l : Star X →ₗ[k] R) (z : R) (p q : ℕ) :
    Bidegree k X RP (p,q) →ₗ[k] R :=
  TensorProduct.lift ((LinearMap.mul k R).compl₂
    ((LinearMap.toSpanSingleton k R (z^q)).comp (coord q).toLinearMap) |>.comp
      (l.comp (DirectSum.lof k ℕ (P202Specs.CupProduct.H k X) p)))

def evaluateRP (X : TopCat.{0}) (l : Star X →ₗ[k] R) (z : R) : Star (prodRP X) →ₗ[k] R :=
  (DirectSum.toModule k _ _ (fun n => DirectSum.toModule k _ _ fun i : Diagonal n =>
    componentEval X l z i.val.1 i.val.2) : Total k X RP →ₗ[k] R).comp (splitRP X).toLinearMap

lemma evaluate_of (X : TopCat.{0}) (l : Star X →ₗ[k] R) (z : R) (p q : ℕ) (x : Abs X p) :
    evaluateRP X l z (base X (starOf X p x) * param X ^ q) = l (starOf X p x) * z^q := by
  unfold evaluateRP
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,split_pure]
  unfold Top03Specs.AbsoluteProductAlgebra.pure
  rw [← DirectSum.lof_eq_of k,DirectSum.toModule_lof,← DirectSum.lof_eq_of k,DirectSum.toModule_lof]
  change l (starOf X p x) * (coord q (gen q) • z^q) = _
  rw [coord_gen,one_smul]


lemma evaluate_base (X : TopCat.{0}) (l : Star X →ₗ[k] R) (z : R) (x : Star X) (q : ℕ) :
    evaluateRP X l z (base X x * param X ^ q) = l x * z^q := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of p y => exact evaluate_of X l z p q y
  | add x y hx hy => rw [map_add,add_mul,map_add,hx,hy,map_add,add_mul]

lemma star_comm (X : TopCat.{0}) (x y : Star X) : x*y = y*x := by
  induction x using DirectSum.induction_on with
  | zero => rw [zero_mul,mul_zero]
  | add x y hx hy => rw [add_mul,hx,hy,mul_add]
  | of p x =>
    induction y using DirectSum.induction_on with
    | zero => rw [zero_mul,mul_zero]
    | add a b ha hb => rw [mul_add,ha,hb,add_mul]
    | of q y =>
      have eq := (μ.ring X).graded_commutative p q x y
      have neg (a : ℕ) (z : Abs X (q+p)) : (-1 : ℤ)^a • z = z := by
        induction a with
        | zero => rw [pow_zero,one_smul]
        | succ a ih =>
          rw [pow_succ',mul_smul,ih,neg_one_smul]
          exact neg_eq_of_add_eq_zero_left (ZModModule.add_self z)
      rw [neg] at eq
      exact (star_mul (X := X) (p := p) (q := q) x y).symm.trans
        ((DirectSum.of_eq_of_gradedMonoid_eq eq).trans (star_mul (X := X) (p := q) (q := p) y x))


set_option maxHeartbeats 600000
variable (S : Squares) {X : TopCat.{0}}
def coeffSq (p i : ℕ) (x : Abs X p) := starOf X (p+i) (S.Sq X p i x)
def term (p : ℕ) (x : Abs X p) (i : ℕ) : Star (prodRP X) :=
  base X (coeffSq S p i x) * param X ^ (p-i)

lemma term_zero (p : ℕ) (x : Abs X p) (i : ℕ) (hi : p < i) : term S p x i = 0 := by
  unfold term coeffSq
  rw [S.laws.absolute_unstable X p i hi,LinearMap.zero_apply,map_zero,map_zero,zero_mul]

def powerGrade (X : TopCat.{0}) (p : ℕ) :
    P202Specs.CupProduct.H k X p →+ Star (prodRP X) where
  toFun x := ∑ i ∈ Finset.range (p+1), term S p x i
  map_zero' := by
    apply Finset.sum_eq_zero; intro i _
    unfold term coeffSq
    rw [map_zero,map_zero,map_zero,zero_mul]
  map_add' x y := by simp only [term,coeffSq,map_add,add_mul,Finset.sum_add_distrib]

def powerStar (X : TopCat.{0}) : Star X →+ Star (prodRP X) :=
  DirectSum.toAddMonoid (powerGrade S X)

lemma power_of (p : ℕ) (x : Abs X p) :
    powerStar S X (starOf X p x) = ∑ i ∈ Finset.range (p+1), term S p x i := by
  unfold powerStar starOf
  rw [DirectSum.toAddMonoid_of]
  rfl

lemma cartan_star (p q j : ℕ) (x : Abs X p) (y : Abs X q) :
    coeffSq S (p+q) j ((μ.ring X).product p q x y) =
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j, coeffSq S p a.1 x * coeffSq S q a.2 y := by
  have h := S.internal X p q j x y
  unfold coeffSq
  refine (congrArg (starOf X _) h).trans ?_
  rw [map_sum,← Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_cast]
  exact star_mul _ _

lemma cartan_term (p q j : ℕ) (x : Abs X p) (y : Abs X q) :
    term S (p+q) ((μ.ring X).product p q x y) j =
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j, term S p x a.1 * term S q y a.2 := by
  unfold term
  rw [cartan_star,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ hab
  have he : a+b = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  dsimp only
  rw [map_mul]
  by_cases ha : p < a
  · unfold coeffSq; rw [S.laws.absolute_unstable X p a ha,LinearMap.zero_apply,map_zero,map_zero,zero_mul,zero_mul,zero_mul,zero_mul]
  by_cases hb : q < b
  · unfold coeffSq; rw [S.laws.absolute_unstable X q b hb,LinearMap.zero_apply,map_zero,map_zero,mul_zero,zero_mul,zero_mul,mul_zero]
  rw [show p+q-j = p-a+(q-b) by omega,pow_add]
  rw [mul_assoc, mul_assoc]
  congr 1
  rw [← mul_assoc,← mul_assoc,star_comm _ (base X (coeffSq S q b y))]

lemma power_product (p q : ℕ) (x : Abs X p) (y : Abs X q) :
    powerStar S X (starOf X p x * starOf X q y) =
      powerStar S X (starOf X p x) * powerStar S X (starOf X q y) := by
  rw [← star_mul,power_of,power_of,power_of,Finset.sum_mul_sum]
  let s := Finset.range (p+1) ×ˢ Finset.range (q+1)
  have h : ∀ i ∈ s, i.1+i.2 ∈ Finset.range (p+q+1) := by
    simp only [s,Finset.mem_product,Finset.mem_range]
    intros; omega
  rw [← Finset.sum_product' (Finset.range (p+1)) (Finset.range (q+1))]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : ℕ × ℕ => i.1+i.2) h]
  apply Finset.sum_congr rfl
  intro j _
  rw [cartan_term]
  symm
  apply Finset.sum_subset
  · exact fun _ hi => Finset.HasAntidiagonal.mem_antidiagonal.mpr (Finset.mem_filter.mp hi).2
  · intro i hi ho
    have h' : i ∉ s := fun hm => ho (Finset.mem_filter.mpr ⟨hm,Finset.HasAntidiagonal.mem_antidiagonal.mp hi⟩)
    simp only [s,Finset.mem_product,Finset.mem_range] at h'
    by_cases h₁ : p < i.1
    · rw [term_zero S _ _ _ h₁,zero_mul]
    rw [term_zero S q y i.2 (by omega),mul_zero]


lemma power_mul (x y : Star X) : powerStar S X (x*y) = powerStar S X x * powerStar S X y := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [add_mul,map_add,ha,hb,map_add,add_mul]
  | of p a =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add b c hb hc => rw [mul_add,map_add,hb,hc,map_add,mul_add]
    | of q b => exact power_product S p q a b

lemma power_eq (p : ℕ) (x : Abs X p) :
    powerStar S X (starOf X p x) =
      starOf (prodRP X) (p+p) (polynomial μ RealProjective.xClass S.Sq X p x) := by
  rw [power_of,polynomial_star S.laws]
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  rw [dite_eq_left (Finset.mem_range.mp hi)]
  have eq : S.Sq (prodRP X) p i (hPullback k (fstMap X RP) p x) =
      hPullback k (fstMap X RP) (p+i) (S.Sq X p i x) := S.laws.absolute_natural _ _ _ _
  unfold term coeffSq base param
  rw [pb_of,pb_of]
  exact congrArg (fun t => starOf (prodRP X) (p+i) t *
    starOf (prodRP X) 1 (hPullback k (sndMap X RP) 1 RealProjective.xClass) ^ (p-i)) eq.symm


lemma power_pow (x : Star X) (n : ℕ) : powerStar S X (x^n) = (powerStar S X x)^n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    change powerStar S X (starOf X 0 (cupUnit k X)) = _
    rw [power_of,Finset.sum_range_one]
    unfold term coeffSq
    rw [S.laws.absolute_zero,LinearMap.id_apply,pow_zero,mul_one]
    exact map_one (base X)
  | succ n ih => rw [pow_succ,power_mul,ih,pow_succ]

abbrev sVar (X : TopCat.{0}) := param (prodRP X)
abbrev tVar (X : TopCat.{0}) := base (prodRP X) (param X)
abbrev twiceBase (X : TopCat.{0}) := (base (prodRP X)).comp (base X)

lemma power_param (X : TopCat.{0}) :
    powerStar S (prodRP X) (param X) = tVar X * sVar X + (tVar X)^2 := by
  let u := hPullback k (sndMap X RP) 1 RealProjective.xClass
  have he : param X = starOf (prodRP X) 1 u := pb_of _ _ _
  unfold tVar sVar
  rw [he,power_of,Finset.sum_range_succ,Finset.sum_range_one]
  unfold term coeffSq
  rw [S.laws.absolute_zero,LinearMap.id_apply,S.laws.absolute_top]
  simp only [Nat.sub_zero,Nat.sub_self,pow_one,pow_zero,mul_one,pow_two]
  rw [← map_mul,← star_mul]
  rfl

lemma coeff_base (p i : ℕ) (x : Abs X p) :
    coeffSq S p i (hPullback k (fstMap X RP) p x) = base X (coeffSq S p i x) := by
  unfold coeffSq base
  rw [pb_of]
  exact congrArg (starOf _ _) (S.laws.absolute_natural _ _ _ _)

def piece (X : TopCat.{0}) (a : Star X) (i j : ℕ) : Star (twice X) :=
  twiceBase X a * sVar X ^ i * (tVar X * sVar X + tVar X ^ 2)^j

lemma iterated_star (n : ℕ) (x : Abs X n) :
    starOf (twice X) ((n+n)+(n+n)) (iterated S X n x) =
      ∑ j ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n+j+1),
        piece X (coeffSq S (n+j) i (S.Sq X n j x)) (n+j-i) (n-j) := by
  unfold iterated
  rw [canonical,← power_eq,canonical,← power_eq,power_of,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold term
  rw [power_mul,power_pow,power_param]
  unfold coeffSq base
  rw [pb_of,power_of,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  unfold term
  rw [coeff_base]
  rfl


lemma eval_binomial {A : Type} [Ring A] (comm : ∀ a b : A, a*b = b*a)
    (E : A →+ R) (x u v : A) (a s t : R)
    (h : ∀ i j : ℕ, E (x*u^i*v^j) = a*s^i*t^j) (i n : ℕ) :
    E (x*u^i*(v*u+v^2)^n) = a*s^i*(t*s+t^2)^n := by
  let : CommRing A := { (inferInstance : Ring A) with mul_comm := comm }
  suffices ∀ i j : ℕ, E (x*u^i*v^j*(v*u+v^2)^n) = a*s^i*t^j*(t*s+t^2)^n by
    simpa using this i 0
  induction n with
  | zero => intro i j; simp [h]
  | succ n ih =>
    intro i j
    rw [show x*u^i*v^j*(v*u+v^2)^(n+1) =
      x*u^(i+1)*v^(j+1)*(v*u+v^2)^n + x*u^i*v^(j+2)*(v*u+v^2)^n by ring,
      map_add,ih,ih]
    ring

abbrev evTwo (X : TopCat.{0}) (l : Star X →ₗ[k] R) (s t : R) :=
  evaluateRP (prodRP X) (evaluateRP X l t) s

lemma ev_monomial (l : Star X →ₗ[k] R) (s t : R) (a : Star X) (i j : ℕ) :
    evTwo X l s t (twiceBase X a * sVar X ^ i * tVar X ^ j) = l a * s^i*t^j := by
  have e : twiceBase X a * sVar X ^ i * tVar X ^ j =
      base (prodRP X) (base X a * param X ^ j) * param (prodRP X) ^ i := by
    rw [map_mul,map_pow,mul_assoc,star_comm _ (sVar X ^ i),← mul_assoc]
    rfl
  rw [e,evTwo,evaluate_base,evaluate_base]
  ring

lemma ev_piece (l : Star X →ₗ[k] R) (s t : R) (a : Star X) (i j : ℕ) :
    evTwo X l s t (piece X a i j) = l a * s^i*(t*s+t^2)^j :=
  eval_binomial (star_comm _) (evTwo X l s t).toAddMonoidHom _ _ _ _ _ _ (ev_monomial l s t a) i j

lemma pb_comp {A B C : TopCat.{0}} (f : A ⟶ B) (g : B ⟶ C) (x : Star C) :
    pb f (pb g x) = pb (f ≫ g) x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | of n a =>
    change pb f (pb g (starOf C n a)) = pb _ (starOf C n a)
    rw [pb_of,pb_of,pb_of,abs_comp]

lemma swap_vars (X : TopCat.{0}) :
    pb (interchange X) (sVar X) = tVar X ∧ pb (interchange X) (tVar X) = sVar X ∧
    ∀ a : Star X, pb (interchange X) (twiceBase X a) = twiceBase X a := by
  unfold sVar tVar twiceBase param base
  simp only [RingHom.comp_apply,pb_comp]
  exact ⟨rfl,rfl,fun _ => rfl⟩

lemma ev_swap (l : Star X →ₗ[k] R) (s t : R) (a : Star X) (i j : ℕ) :
    evTwo X l s t (pb (interchange X) (piece X a i j)) = l a * t^i*(s*t+s^2)^j := by
  obtain ⟨hs,ht,hb⟩ := swap_vars X
  unfold piece
  simp only [map_mul,map_pow,map_add,hb,hs,ht]
  apply eval_binomial (star_comm _) (evTwo X l s t).toAddMonoidHom
  intro m n
  change evTwo X l s t (twiceBase X a * tVar X ^ m * sVar X ^ n) = _
  rw [mul_assoc,star_comm _ (tVar X ^ m),← mul_assoc,ev_monomial]
  ring


def weight (m : ℕ) (l : Abs X m →ₗ[k] k) : Star X →ₗ[k] R :=
  (Algebra.linearMap k R).comp (l.comp (DirectSum.component k ℕ (P202Specs.CupProduct.H k X) m))

lemma weight_self (m : ℕ) (l : Abs X m →ₗ[k] k) (x : Abs X m) :
    weight m l (starOf X m x) = Polynomial.C (l x) := by
  exact congrArg (fun a => Polynomial.C (l a))
    (DirectSum.component.lof_self k (M := P202Specs.CupProduct.H k X) m x)

lemma weight_other (m : ℕ) (l : Abs X m →ₗ[k] k) (p : ℕ) (x : Abs X p) (h : p ≠ m) :
    weight m l (starOf X p x) = 0 := by
  have eq := DirectSum.component.of k (M := P202Specs.CupProduct.H k X) m p x
  rw [dite_eq_right h] at eq
  exact (congrArg (fun a => Polynomial.C (l a)) eq).trans (by rw [map_zero,map_zero])

lemma weight_entry (n d : ℕ) (x : Abs X n) (l : Abs X (n+d) →ₗ[k] k) (j : Fin (d+1)) :
    weight (n+d) l (coeffSq S (n+j.val) (d-j.val) (S.Sq X n j.val x)) =
      Polynomial.C (entry S X n d x l j) := by
  unfold entry Squares.compose
  rw [← weight_self,star_cast,star_cast]
  rfl

def rowSum (n d : ℕ) (x : Abs X n) (l : Abs X (n+d) →ₗ[k] k) (s t : R) (j : ℕ) :=
  ∑ i ∈ Finset.range (n+j+1),
    weight (n+d) l (coeffSq S (n+j) i (S.Sq X n j x)) * s^(n+j-i) * (t*s+t^2)^(n-j)

lemma row_vanish (n d : ℕ) (x : Abs X n) (l : Abs X (n+d) →ₗ[k] k) (s t : R) (j : ℕ)
    (h : n < j ∨ d < j) : rowSum S n d x l s t j = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  unfold coeffSq
  rcases h with h|h
  · rw [S.laws.absolute_unstable X n j h,LinearMap.zero_apply,map_zero,map_zero,map_zero,
      zero_mul,zero_mul]
  rw [weight_other _ _ _ _ (by omega),zero_mul,zero_mul]

lemma row_value (n d : ℕ) (x : Abs X n) (l : Abs X (n+d) →ₗ[k] k) (s t : R)
    (j : Fin (d+1)) :
    rowSum S n d x l s t j.val = Polynomial.C (entry S X n d x l j) *
      s^(n+j.val-(d-j.val)) * (t*s+t^2)^(n-j.val) := by
  by_cases h : n+j.val < d-j.val
  · rw [support S X n d x l j (.inr h),map_zero,zero_mul,zero_mul]
    apply Finset.sum_eq_zero
    intro i hi
    have := Finset.mem_range.mp hi
    unfold coeffSq
    rw [weight_other _ _ _ _ (by omega),zero_mul,zero_mul]
  unfold rowSum
  rw [Finset.sum_eq_single_of_mem (d-j.val) (Finset.mem_range.mpr (by omega)),weight_entry]
  intro i hi ne
  unfold coeffSq
  rw [weight_other _ _ _ _ (by omega),zero_mul,zero_mul]

lemma sum_rows (n d : ℕ) (x : Abs X n) (l : Abs X (n+d) →ₗ[k] k) (s t : R) :
    ∑ j ∈ Finset.range (n+1), rowSum S n d x l s t j =
      IteratedPowerSpec.expansion n d (entry S X n d x l) s t := by
  trans ∑ j ∈ Finset.range (d+1), rowSum S n d x l s t j
  · rcases le_total n d with h|h
    · apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j _ hj
      exact row_vanish S n d x l s t j (.inl (by simp at hj; omega))
    · symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j _ hj
      exact row_vanish S n d x l s t j (.inr (by simp at hj; omega))
  unfold IteratedPowerSpec.expansion
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  rw [dite_eq_left (Finset.mem_range.mp hj)]
  exact row_value S n d x l s t ⟨j,Finset.mem_range.mp hj⟩

theorem formalSymmetry : IteratedPowerSpec.formalSymmetry := by
  intro S X n d x l s t
  have h : hPullback k (interchange X) ((n+n)+(n+n)) (iterated S X n x) = iterated S X n x :=
    symmetry S X n x
  have e := congrArg (starOf (twice X) ((n+n)+(n+n))) h
  rw [← pb_of,iterated_star] at e
  have f := congrArg (evTwo X (weight (n+d) l) s t) e.symm
  simp only [map_sum,ev_piece,ev_swap] at f
  rw [← sum_rows,← sum_rows]
  exact f

theorem identity : IteratedPowerSpec.identity := identity_of_formal formalSymmetry

end Algebra
end IndexGeometry.TOP05.IteratedPower
