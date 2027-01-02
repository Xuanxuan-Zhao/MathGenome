import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftBundleGeometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CornerCoefficient

noncomputable section
open scoped Manifold ContDiff Topology
open Set
namespace IndexGeometry.GEO12.Support.CornerCoefficient
open LiftBundleGeometry

set_option maxHeartbeats 800000
abbrev Vec (n : ℕ) := Fin n → ℂ
abbrev Mat (n m : ℕ) := Fin n → Vec m
abbrev Auto (n : ℕ) := Vec n ≃ₗ[ℂ] Vec n
variable {n m : ℕ}

def flip : Mat n m ≃ₗ[ℂ] Mat m n where
  toFun u j i := u i j
  invFun u j i := u i j
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def flat : Mat n m ≃ₗ[ℂ] Vec (n*m) where
  toFun u i := u (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  invFun v i j := v (finProdFinEquiv (i,j))
  left_inv u := by funext i j; simp
  right_inv v := by funext i; exact congrArg v (finProdFinEquiv.apply_symm_apply i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def left (A : Auto n) : Mat n m ≃ₗ[ℂ] Mat n m :=
  (flip.trans (LinearEquiv.piCongrRight fun _ => A)).trans flip

def both (A : Auto n) (B : Auto m) : Mat n m ≃ₗ[ℂ] Mat n m :=
  (left A).trans (LinearEquiv.piCongrRight fun _ => B)

lemma expand (A : Auto n) (u : Vec n) (i) :
    A u i = ∑ j, u j * A (Pi.single j 1) i := by
  conv_lhs => arg 2; rw [pi_eq_sum_univ' u]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

lemma commute (A : Auto n) (B : Auto m) (u : Mat n m) (i j) :
    both A B u i j = A (fun k => B (u k) j) i := by
  change B (fun l => A (fun k => u k l) i) j = _
  rw [expand, expand A]
  simp only [expand A (fun k => u k _), expand B (u _), Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

lemma compose (A C : Auto n) (B D : Auto m) (u : Mat n m) :
    both C D (both A B u) = both (A.trans C) (B.trans D) u := by
  funext i
  change D (fun j => C (fun k => both A B u k j) i) = D (B (fun j => C (A (fun k => u k j)) i))
  apply congrArg D
  funext j
  exact (commute C B (left A u) i j).symm

variable {K : CompactGroup} {X F M : Manifold} {P : Principal K X} {r : BaseAction K F}
    (Z : Associated P r M) (E : SmoothBundle X ℂ) {V : SmoothBundle F ℂ} (L : LinearAction r V)

def idx (P : Principal K X) (x : X) := (Results.covers P x).choose
lemma mem (P : Principal K X) (x : X) : x ∈ P.U (idx P x) :=
  P.supp _ (Results.covers P x).choose_spec

lemma gauge_mul (i : Fin P.n) (q : P.Q) (g : K.G) (h : P.π q ∈ P.U i) :
    P.gauge i (P.right q g) = P.gauge i q * g := by
  have e := P.unique i _ h (P.gauge i q * g)
  rwa [P.mul,P.trivial _ _ h] at e

lemma coord_heq {y z : F} (b : F) (h : y = z) {u : V.fiber y} {v : V.fiber z}
    (hv : HEq u v) : V.coord b y u = V.coord b z v := by
  subst z
  rw [eq_of_heq hv]

def actFrame (a b : F) (g : K.G) (y : F) : Auto V.rank :=
  ((V.coord a y).symm.trans (L.map g y)).trans (V.coord b _)

def trivialize (q : P.Q) (y : F) : V.fiber y ≃ₗ[ℂ] Vec V.rank :=
  let i := idx P (P.π q)
  (L.map (P.gauge i q) y).trans (V.coord (r.act (P.gauge i q) y) _)

lemma cov (q : P.Q) (g : K.G) (y : F) (v : V.fiber y) :
    trivialize L (P.right q g) y v = trivialize L q (r.act g y) (L.map g y v) := by
  dsimp only [trivialize,LinearEquiv.trans_apply]
  rw [P.invariant,gauge_mul _ q g (mem P _)]
  generalize P.gauge (idx P (P.π q)) q = t
  have aux (b : F) := coord_heq (V := V) b (r.mul t g y) (L.mul t g y v)
  rw [aux, r.mul]

def change (a b x : X) : Auto E.rank := (E.coord a x).symm.trans (E.coord b x)
def frame (a : X) (b : F) (q : P.Q) (y : F) :=
  both (change E (P.π q) a (P.π q)) ((trivialize L q y).symm.trans (V.coord b y))

def ix (c : M) := idx P (Z.base c)
def center (c : M) := Z.read (ix Z c) c
def lift (c z : M) : P.Q × F := (P.sec (ix Z c) (Z.base z), Z.read (ix Z c) z)
def localFrame (c z : M) := frame E L (Z.base c) (center Z c) (lift Z c z).1 (lift Z c z).2

lemma frame_right (a a' : X) (b b' : F) (q : P.Q) (g : K.G) (y : F) (u) :
    frame E L a' b' q (r.act g y) u =
      both (change E a a' (P.π (P.right q g))) (actFrame L b b' g y)
        (frame E L a b (P.right q g) y u) := by
  unfold frame
  rw [compose]
  have h : (trivialize L (P.right q g) y).symm.trans (L.map g y) =
      (trivialize L q (r.act g y)).symm := by
    ext v
    apply (trivialize L q (r.act g y)).injective
    rw [LinearEquiv.trans_apply,← cov,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  congr 2
  · ext v
    rw [P.invariant]; simp [change]
  · apply LinearEquiv.ext; intro v
    simp only [LinearEquiv.trans_apply,actFrame,LinearEquiv.symm_apply_apply]
    exact congrArg (V.coord b' _) (congrArg (fun e => e v) h.symm)

lemma local_eq (a : X) (b : F) (c : M) (q : P.Q) (y : F)
    (h : P.π q ∈ P.U (ix Z c)) (u) :
    localFrame Z E L c (Z.pair q y) u =
      both (change E a (Z.base c) (P.π q)) (actFrame L b (center Z c) (P.gauge (ix Z c) q) y)
        (frame E L a b q y u) := by
  simp only [localFrame,lift,Z.proj,Results.read_pair Z _ q h]
  rw [frame_right E L a _ b, P.trivial _ _ h]

lemma inverse_act (a b : F) (g : K.G) (y : F) :
    (actFrame L a b g y).symm = actFrame L b a g⁻¹ (r.act g y) := by
  apply LinearEquiv.ext; intro v
  obtain ⟨w,rfl⟩ := (actFrame L a b g y).surjective v
  rw [LinearEquiv.symm_apply_apply]
  simp only [actFrame,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  have hv : HEq (L.map g⁻¹ _ (L.map g y ((V.coord a y).symm w))) ((V.coord a y).symm w) :=
    (L.mul g⁻¹ g y _).symm.trans (by rw [inv_mul_cancel]; exact L.one _ _)
  have e := coord_heq (V := V) a (by rw [← r.mul,inv_mul_cancel,r.one] :
    r.act g⁻¹ (r.act g y) = y) hv
  simpa using e.symm


lemma both_inv (A : Auto n) (B : Auto m) :
    (both A B).symm = both A.symm B.symm := by
  apply LinearEquiv.ext
  intro v
  obtain ⟨w,rfl⟩ := (both A B).surjective v
  rw [LinearEquiv.symm_apply_apply,compose]
  funext i j
  change w i j = B.symm (B (fun l => A.symm (A (fun k => w k l)) i)) j
  simp

def patch (c : M) : Set M :=
  (Z.region (ix Z c) ∩ Z.read (ix Z c) ⁻¹' V.patch (center Z c)) ∩
    Z.base ⁻¹' E.patch (Z.base c)

def domain (a : X) (b : F) (c : M) : Set (P.Q × F) :=
  {p | P.π p.1 ∈ E.patch a ∧ p.2 ∈ V.patch b ∧ Z.pair p.1 p.2 ∈ patch Z E (V := V) c}

lemma within {a : X} {b : F} {c : M} {p : P.Q × F} (h : p ∈ domain Z E (V := V) a b c) :
    P.π p.1 ∈ P.U (ix Z c) ∧ P.π p.1 ∈ E.patch (Z.base c) ∧
    r.act (P.gauge (ix Z c) p.1) p.2 ∈ V.patch (center Z c) := by
  have hu : Z.base (Z.pair p.1 p.2) ∈ P.U (ix Z c) := h.2.2.1.1
  rw [Z.proj] at hu
  refine ⟨hu, ?_, ?_⟩
  · rw [← Z.proj p.1 p.2]
    exact h.2.2.2
  · rw [← Results.read_pair Z _ _ hu]
    exact h.2.2.1.2

lemma smooth_both {S : Set (P.Q × F)} (A : P.Q × F → Auto n) (B : P.Q × F → Auto m)
    (ha : ∀ u i, ContMDiffOn (P.Q.model.prod F.model) 𝓘(ℝ, ℂ) ∞ (fun p => A p u i) S)
    (hb : ∀ v j, ContMDiffOn (P.Q.model.prod F.model) 𝓘(ℝ, ℂ) ∞ (fun p => B p v j) S)
    (u : Mat n m) (i j) :
    ContMDiffOn (P.Q.model.prod F.model) 𝓘(ℝ, ℂ) ∞ (fun p => both (A p) (B p) u i j) S := by
  -- multiplication of complex coordinates is real smooth
  let : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ :=
    ⟨ContMDiff.clm_apply (ContMDiff.clm_apply
      (contMDiff_const (c := ContinuousLinearMap.mul ℝ ℂ)) contMDiff_fst) contMDiff_snd⟩
  refine ContMDiffOn.congr (f := fun p => ∑ l, A p (fun k => u k l) i *
    B p (Pi.single l 1) j) ?_ (fun p _ => expand (B p) (left (A p) u i) j)
  exact contMDiffOn_finsetSum fun l _ => (ha _ _).mul (hb _ _)


lemma backward (a : X) (b : F) (c : M) (v : Mat E.rank V.rank) (i j) :
    ContMDiffOn (P.Q.model.prod F.model) 𝓘(ℝ, ℂ) ∞
      (fun p => localFrame Z E L c (Z.pair p.1 p.2) ((frame E L a b p.1 p.2).symm v) i j)
      (domain Z E (V := V) a b c) := by
  refine (smooth_both (P := P) (F := F) (S := domain Z E (V := V) a b c)
    (fun p => change E a (Z.base c) (P.π p.1))
    (fun p => actFrame L b (center Z c) (P.gauge (ix Z c) p.1) p.2) ?_ ?_ v i j).congr ?_
  · intro u k
    exact ContMDiffOn.comp (E.transition (Z.base c) a u k)
      (ContMDiff.comp (show ContMDiff _ _ ∞ P.π from P.smooth) contMDiff_fst).contMDiffOn
      (fun p h => ⟨(within Z E h).2.1,h.1⟩)
  · intro u k
    exact (L.smooth b (center Z c) u k).comp
      (((P.gaugeSmooth _).comp contMDiffOn_fst (fun p h => (within Z E h).1)).prodMk contMDiffOn_snd)
      (fun p h => ⟨h.2.1,(within Z E h).2.2⟩)
  · intro p h
    rw [local_eq Z E L a b c _ _ (within Z E h).1,LinearEquiv.apply_symm_apply]

lemma forward (a : X) (b : F) (c : M) (v : Mat E.rank V.rank) (i j) :
    ContMDiffOn (P.Q.model.prod F.model) 𝓘(ℝ, ℂ) ∞
      (fun p => frame E L a b p.1 p.2 ((localFrame Z E L c (Z.pair p.1 p.2)).symm v) i j)
      (domain Z E (V := V) a b c) := by
  refine (smooth_both (P := P) (F := F) (S := domain Z E (V := V) a b c)
    (fun p => change E (Z.base c) a (P.π p.1))
    (fun p => actFrame L (center Z c) b (P.gauge (ix Z c) p.1)⁻¹
      (r.act (P.gauge (ix Z c) p.1) p.2)) ?_ ?_ v i j).congr ?_
  · intro u k
    exact ContMDiffOn.comp (E.transition a (Z.base c) u k)
      (ContMDiff.comp (show ContMDiff _ _ ∞ P.π from P.smooth) contMDiff_fst).contMDiffOn
      (fun p h => ⟨h.1,(within Z E h).2.1⟩)
  · intro u k
    have hg : ContMDiffOn (P.Q.model.prod F.model) K.G.model ∞
        (fun p => P.gauge (ix Z c) p.1) (domain Z E (V := V) a b c) :=
      (P.gaugeSmooth _).comp contMDiffOn_fst (fun p h => (within Z E h).1)
    exact (L.smooth (center Z c) b u k).comp
      ((ContMDiff.comp_contMDiffOn K.inv hg).prodMk
        (r.smooth.comp_contMDiffOn (hg.prodMk contMDiffOn_snd)))
      (fun p h => ⟨(within Z E h).2.2,by
        change r.act (P.gauge (ix Z c) p.1)⁻¹ (r.act (P.gauge (ix Z c) p.1) p.2) ∈ V.patch b
        rw [← r.mul,inv_mul_cancel,r.one]
        exact h.2.1⟩)
  · intro p h
    have e := local_eq Z E L a b c p.1 p.2 (within Z E h).1
      ((localFrame Z E L c (Z.pair p.1 p.2)).symm v)
    rw [LinearEquiv.apply_symm_apply] at e
    have t := (LinearEquiv.symm_apply_eq _).mpr e
    rw [both_inv,inverse_act] at t
    rw [← t]; rfl


lemma read_smooth (c : M) : ContMDiffOn M.model F.model ∞ (Z.read (ix Z c)) (Z.region (ix Z c)) :=
  contMDiff_snd.comp_contMDiffOn (Results.leave_smooth Z _)

def total : SmoothBundle M ℂ where
  rank := E.rank * V.rank
  fiber _ := Mat E.rank V.rank
  patch := patch Z E (V := V)
  opened c := ((read_smooth Z c).continuousOn.isOpen_inter_preimage
    (Results.region_open Z _) (V.opened _)).inter
      ((E.opened _).preimage (ContMDiff.continuous Z.baseSmooth))
  covers c := ⟨⟨mem P _,V.covers _⟩,E.covers _⟩
  coord c z := (localFrame Z E L c z).trans flat
  transition c d v j := by
    have hs : ContMDiffOn M.model (P.Q.model.prod F.model) ∞ (lift Z d)
        (patch Z E (V := V) c ∩ patch Z E (V := V) d) :=
      ((P.secSmooth _).comp (ContMDiff.contMDiffOn Z.baseSmooth)
        (fun z h => h.2.1.1)).prodMk ((read_smooth Z d).mono fun z h => h.2.1.1)
    have he (z : M) (h : z ∈ patch Z E (V := V) d) :
        Z.pair (lift Z d z).1 (lift Z d z).2 = z :=
      Results.enter_leave Z _ _ h.1.1
    have hm : MapsTo (lift Z d) (patch Z E (V := V) c ∩ patch Z E (V := V) d)
        (domain Z E (V := V) (Z.base d) (center Z d) c) := by
      intro z h
      refine ⟨?_,h.2.1.2,?_⟩
      · change P.π (P.sec _ _) ∈ E.patch _
        rw [P.proj _ _ h.2.1.1]
        exact h.2.2
      · rw [he z h.2]
        exact h.1
    refine ((backward Z E L _ _ _ (flat.symm v) (finProdFinEquiv.symm j).1
      (finProdFinEquiv.symm j).2).comp hs hm).congr ?_
    intro z h
    simp only [Function.comp_apply,he z h.2]
    rfl


def row (a : X) (q : P.Q) (y : F) :
    Mat E.rank V.rank ≃ₗ[ℂ] (Fin E.rank → V.fiber y) :=
  (left (change E (P.π q) a (P.π q))).trans
    (LinearEquiv.piCongrRight fun _ => (trivialize L q y).symm)

def col (b : F) (q : P.Q) (y : F) :
    Mat E.rank V.rank ≃ₗ[ℂ] (Fin V.rank → E.fiber (P.π q)) :=
  ((LinearEquiv.piCongrRight (fun _ : Fin E.rank =>
    (trivialize L q y).symm.trans (V.coord b y))).trans flip).trans
      (LinearEquiv.piCongrRight fun _ => (E.coord (P.π q) (P.π q)).symm)

def coefficient : Coeff Z E L where
  total := total Z E L
  rows := row E L
  cols := col E L
  rectangle a b q y u k l :=
    commute (change E (P.π q) a (P.π q)) ((trivialize L q y).symm.trans (V.coord b y)) u k l
  covariance a q g y s k := by
    let f : M → Mat E.rank V.rank := s
    change (trivialize L q (r.act g y)).symm
      (left (change E (P.π q) a (P.π q)) (f (Z.pair q (r.act g y))) k) =
      L.map g y ((trivialize L (P.right q g) y).symm
        (left (change E (P.π (P.right q g)) a (P.π (P.right q g)))
          (f (Z.pair (P.right q g) y)) k))
    apply (trivialize L q (r.act g y)).injective
    rw [LinearEquiv.apply_symm_apply,← cov,LinearEquiv.apply_symm_apply,P.invariant,Z.orbit]
  forward a b c u k l := forward Z E L a b c (flat.symm u) k l
  backward a b c v j := backward Z E L a b c v
    (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

end IndexGeometry.GEO12.Support.CornerCoefficient

namespace IndexGeometry.GEO12.Support
open LiftBundleGeometry

theorem cornerCoefficient : ∀ d : BundleData, Nonempty (Coeff d.Z d.E' d.R) :=
  fun d => ⟨CornerCoefficient.coefficient d.Z d.E' d.R⟩

end IndexGeometry.GEO12.Support

