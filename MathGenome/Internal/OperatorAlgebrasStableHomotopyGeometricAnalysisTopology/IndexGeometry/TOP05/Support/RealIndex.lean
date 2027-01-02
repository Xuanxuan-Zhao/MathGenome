import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RealIndex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealClutch
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealLaurent
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealSpectrum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BottInverse

noncomputable section
namespace IndexGeometry.TOP05.RealIndex
open RealSpec RealGluingSpec RealPencilSpec RealGluing RealSpectrum unitInterval
universe u
variable {X : Type u} [TopologicalSpace X] {t : Action X}
  {E F V W P Q R S' : RealBundle t} {n k : ℕ}
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- A normalized pencil splitting with a Real bundle isomorphism. The comparison
argument only uses the spectral bounds and the normalization equation fiberwise. -/
structure Piece (A B : Morph V V) (P : RealBundle t) where
  Q : RealBundle t
  e : Iso (directSum P Q) V
  r : ℝ
  d : ∀ x, Module.End ℂ (P.F x)
  g : ∀ x, Module.End ℂ (Q.F x)
  lo : 0 ≤ r
  hi : r < 1
  onto : ∀ x, Function.Surjective (A.m x + (r : ℂ) • B.m x)
  eqn : ∀ x, ((e.e x).conj ((d x).prodMap (g x))).comp (A.m x + (r : ℂ) • B.m x) =
    (r : ℂ) • A.m x + B.m x
  inner : ∀ x (z : ℂ), 1 ≤ ‖z‖ → Function.Bijective (z • (1 : Module.End ℂ (P.F x)) - d x)
  outer : ∀ x (z : ℂ), ‖z‖ ≤ 1 → Function.Bijective (z • (1 : Module.End ℂ (Q.F x)) - g x)

variable {A B : Morph V V} {C D : Morph W W}

lemma existsPiece [CompactSpace X] [T2Space X] (h : Regular A B) :
    ∃ P, Nonempty (Piece A B P) := by
  obtain ⟨r,hr⟩ := goodExists A B h
  obtain ⟨N,i,j,hj⟩ := RealGluing.retract V
  let K := blocks _ (normalizedAvoids A B r hr h) (N := N) ⟨i,j,hj⟩
  refine ⟨K.P,⟨⟨K.Q,K.e,r,K.d.m,K.g.m,hr.1,hr.2.1,
    fun x => (hr.2.2 r ⟨le_rfl,hr.2.1.le⟩ x).2,?_,K.inner,K.outer⟩⟩⟩
  intro x
  rw [K.diagEq]
  exact normalizedEq A B r hr x

def nilMap (E F : RealBundle t) : Morph E F where
  m _ := 0
  real _ _ := (map_zero _).symm
  cont i j v := by simp only [LinearMap.zero_apply,map_zero]; exact continuousOn_const

def Piece.inc (a : Piece A B P) : Morph P V :=
  Ops.comp (Ops.ofIso a.e) (Ops.pair (Ops.ident _) (nilMap _ _))
def Piece.ret (a : Piece A B P) : Morph V P :=
  Ops.comp (Ops.fst _ _) (Ops.ofIso (isoSymm a.e))

lemma Piece.left (a : Piece A B P) (x) (v : P.F x) : a.ret.m x (a.inc.m x v) = v :=
  congrArg Prod.fst ((a.e.e x).symm_apply_apply (v,0))

lemma Piece.natural (a : Piece A B P) (b : Piece C D Q) (x : X)
    (l : V.F x →ₗ[ℂ] W.F x)
    (ha : ∀ v, l (A.m x v) = C.m x (l v)) (hb : ∀ v, l (B.m x v) = D.m x (l v))
    (v : P.F x) : b.inc.m x (b.ret.m x (l (a.inc.m x v))) = l (a.inc.m x v) :=
  Pencil.innerMapped (U := P.F x) (V := a.Q.F x) (R := Q.F x) (S := b.Q.F x)
    (a.e.e x) (b.e.e x) _ _ _ _ l ha hb _ _ _ _ b.r a.r b.lo b.hi a.lo a.hi
    (a.onto x) (a.eqn x) (b.eqn x) (a.inner x) (b.outer x) v

lemma inverseClass (i : Morph E F) (j : Morph F E)
    (h : ∀ x v, j.m x (i.m x v) = v) (k : ∀ x v, i.m x (j.m x v) = v) :
    ofBundle t E = ofBundle t F :=
  of_iso (isoOfBijective i fun x => ⟨Function.LeftInverse.injective (h x),
    Function.RightInverse.surjective (k x)⟩)

lemma unique (a : Piece A B P) (b : Piece A B Q) :
    ofBundle t P = ofBundle t Q := by
  apply inverseClass (Ops.comp b.ret a.inc) (Ops.comp a.ret b.inc)
  · intro x v
    exact (congrArg (a.ret.m x) (a.natural b x LinearMap.id (fun _ => rfl)
      (fun _ => rfl) v)).trans (a.left x v)
  · intro x v
    exact (congrArg (b.ret.m x) (b.natural a x LinearMap.id (fun _ => rfl)
      (fun _ => rfl) v)).trans (b.left x v)

abbrev ev (A B : Morph V V) (x : X) (w : Circle) (v : V.F x) :=
  (w : ℂ) • A.m x v + B.m x v

/-- Separate changes of input and output frames act on the inner bundle through
the output frame, since normalization divides by the leading term on the right. -/
lemma transportPiece (a : Piece A B P) (i j : Iso V W)
    (h : ∀ x w v, j.e x (ev A B x w v) = ev C D x w (i.e x v)) :
    Nonempty (Piece C D P) := by
  have hc (x) (v : V.F x) : j.e x (A.m x v) = C.m x (i.e x v) ∧
      j.e x (B.m x v) = D.m x (i.e x v) := by
    apply BottInverse.pencil_coeff
    intro w
    rw [← map_smul,← map_add]
    exact h x w v
  have he (x) (v : V.F x) : (C.m x + (a.r : ℂ) • D.m x) (i.e x v) =
      j.e x ((A.m x + (a.r : ℂ) • B.m x) v) := by
    simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,(hc x v).1,(hc x v).2]
  refine ⟨⟨a.Q,isoTrans a.e j,a.r,a.d,a.g,a.lo,a.hi,?_,?_,a.inner,a.outer⟩⟩
  · intro x y
    obtain ⟨z,rfl⟩ := (j.e x).surjective y
    obtain ⟨u,rfl⟩ := a.onto x z
    exact ⟨_,he x u⟩
  intro x
  apply LinearMap.ext
  intro y
  obtain ⟨v,rfl⟩ := (i.e x).surjective y
  rw [LinearMap.comp_apply,he]
  let z := (A.m x + (a.r : ℂ) • B.m x) v
  change j.e x (a.e.e x (((a.d x).prodMap (a.g x))
    ((a.e.e x).symm ((j.e x).symm (j.e x z))))) = _
  rw [LinearEquiv.symm_apply_apply]
  change j.e x ((((a.e.e x).conj ((a.d x).prodMap (a.g x))).comp
    (A.m x + (a.r : ℂ) • B.m x)) v) = _
  rw [a.eqn]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,(hc x v).1,(hc x v).2]


open RealGluing.Products (sumMorph line)

lemma sumClass (a : Piece A B P) (b : Piece C D Q)
    (c : Piece (sumMorph A C) (sumMorph B D) R) :
    ofBundle t R = ofBundle t P + ofBundle t Q := by
  rw [← of_sum]
  apply inverseClass (Ops.comp (sumMorph a.ret b.ret) c.inc)
    (Ops.comp c.ret (sumMorph a.inc b.inc))
  · intro x v
    have h : (sumMorph a.inc b.inc).m x ((sumMorph a.ret b.ret).m x (c.inc.m x v)) =
        c.inc.m x v := Prod.ext
      (c.natural a x (LinearMap.fst ℂ _ _) (fun _ => rfl) (fun _ => rfl) v)
      (c.natural b x (LinearMap.snd ℂ _ _) (fun _ => rfl) (fun _ => rfl) v)
    exact (congrArg (c.ret.m x) h).trans (c.left x v)
  · intro x v
    have u := a.natural c x (LinearMap.inl ℂ _ _) (by
      intro y; exact Prod.ext rfl (map_zero (C.m x)).symm) (by
      intro y; exact Prod.ext rfl (map_zero (D.m x)).symm) v.1
    have w := b.natural c x (LinearMap.inr ℂ _ _) (by
      intro y; exact Prod.ext (map_zero (A.m x)).symm rfl) (by
      intro y; exact Prod.ext (map_zero (B.m x)).symm rfl) v.2
    have h : c.inc.m x (c.ret.m x ((sumMorph a.inc b.inc).m x v)) =
        (sumMorph a.inc b.inc).m x v := by
      have he : (sumMorph a.inc b.inc).m x v =
          (LinearMap.inl ℂ (V.F x) (W.F x)) (a.inc.m x v.1) +
          (LinearMap.inr ℂ (V.F x) (W.F x)) (b.inc.m x v.2) :=
        Prod.ext (add_zero _).symm (zero_add _).symm
      erw [he,map_add,map_add,u,w]
      rfl
    exact (congrArg ((sumMorph a.ret b.ret).m x) h).trans
      (Prod.ext (a.left x v.1) (b.left x v.2))

lemma endpoint {L M : Morph (cylE E) (cylE E)} {U : RealBundle (cylinder t)}
    (a : Piece L M U) (s : I) {A B : Morph E E}
    (h : ∀ x, L.m (x,s) = A.m x) (k : ∀ x, M.m (x,s) = B.m x) :
    Nonempty (Piece A B (pull U (endMap t s))) := by
  refine ⟨⟨pull a.Q (endMap t s),pullIso a.e (endMap t s),a.r,
    fun x => a.d (x,s),fun x => a.g (x,s),a.lo,a.hi,?_,?_,
    fun x => a.inner (x,s),fun x => a.outer (x,s)⟩⟩
  · intro x
    rw [← h,← k]
    exact a.onto (x,s)
  intro x
  rw [← h,← k]
  exact a.eqn (x,s)

variable [CompactSpace X] [T2Space X]

lemma invariant {L M : Morph (cylE E) (cylE E)} (h : Regular L M)
    {A B C D : Morph E E} (a : Piece A B P) (b : Piece C D Q)
    (ha : ∀ x, L.m (x,0) = A.m x) (hb : ∀ x, M.m (x,0) = B.m x)
    (hc : ∀ x, L.m (x,1) = C.m x) (hd : ∀ x, M.m (x,1) = D.m x) :
    ofBundle t P = ofBundle t Q := by
  obtain ⟨U,⟨u⟩⟩ := existsPiece h
  exact (unique a (endpoint u 0 ha hb).some).trans
    ((of_iso (homotopyCore t U).some).trans (unique (endpoint u 1 hc hd).some b))


lemma straight {A B C D : Morph V V} (a : Piece A B P) (b : Piece C D Q)
    (h : ∀ x w (s : I) v, (1-(s.val : ℂ)) • ev A B x w v + (s.val : ℂ) • ev C D x w v = 0 →
      v = 0) : ofBundle t P = ofBundle t Q := by
  apply invariant (L := line A C) (M := line B D) _ a b
  all_goals try solve | intro x; simp [line,RealGluing.Products.blend]
  rintro ⟨x,s⟩ w
  suffices hi : Function.Injective ((w : ℂ) • (line A C).m (x,s) + (line B D).m (x,s)) from ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  apply h x w s v
  change (w : ℂ) • ((1-(s.val : ℂ)) • A.m x v + (s.val : ℂ) • C.m x v) +
    ((1-(s.val : ℂ)) • B.m x v + (s.val : ℂ) • D.m x v) = 0 at hv
  unfold ev
  rw [← hv]
  module

abbrev Minus (a : Coeff E n) (P : RealBundle t) :=
  Piece (leading E n) (trailing a) P

def realizationIso {a : Coeff E n} (L : Realization a V) : Iso (tuples E n) V where
  e := L.c
  intertwine := L.real
  continuous := L.cont
  inverse i j v := continuousOn_pi.mpr (L.back i j v)

lemma fromInner {a : Coeff E n} (h : Inner a P) : Nonempty (Minus a P) := by
  obtain ⟨V,L,Q,e,g,r,d,l,u,reg,eqn,hi,ho⟩ := h
  let b : Piece L.A L.B P := ⟨Q,e,r,d.m,g.m,l,u,
    fun x => (reg r ⟨le_rfl,u.le⟩ x).2,fun x => LinearMap.ext (eqn x),hi,ho⟩
  apply transportPiece b (isoSymm (realizationIso L)) (isoSymm (realizationIso L))
  intro x w v
  obtain ⟨y,rfl⟩ := (L.c x).surjective v
  change (L.c x).symm ((w : ℂ) • L.A.m x (L.c x y) + L.B.m x (L.c x y)) =
    ev (leading E n) (trailing a) x w ((L.c x).symm (L.c x y))
  rw [L.eqn,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  exact ((realize a).eqn x w y).symm

def Valid (a : Coeff E n) := ∀ x w, Function.Bijective (poly a x w)

lemma minusExists {a : Coeff E n} (h : Valid a) : ∃ P, Nonempty (Minus a P) := by
  obtain ⟨V,L,P,Q,e,g,s,_⟩ := spectral a h
  exact ⟨P,fromInner ⟨V,L,Q,e,g,s⟩⟩

lemma evalComp (a : Coeff E n) (x : X) (w : Circle) (v : Tuple E n x) :
    ev (leading E n) (trailing a) x w v = pencil a x w v :=
  (realize a).eqn x w v


lemma regularSum (h : Regular A B) (k : Regular C D) :
    Regular (sumMorph A C) (sumMorph B D) := by
  intro x w
  exact Function.Bijective.prodMap (h x w) (k x w)

lemma constantPiece (E : RealBundle t) :
    Nonempty (Piece (nilMap E E) (Ops.ident E) (trivial t 0)) := by
  refine ⟨⟨E,dropZero E,1/2,fun _ => 0,fun _ => (2 : ℂ) • 1,by norm_num,by norm_num,
    ?_,?_,?_,?_⟩⟩
  · intro x y
    refine ⟨(2 : ℂ) • y,?_⟩
    change 0 + (((1/2 : ℝ) : ℂ)) • (2 : ℂ) • y = y
    rw [zero_add,← mul_smul]
    norm_num
  · intro x
    apply LinearMap.ext
    intro y
    have aux (v : E.F x) : ((dropZero E).e x).symm v = (0,v) := ((dropZero E).e x).symm_apply_apply (0,v)
    rw [LinearMap.comp_apply,LinearEquiv.conj_apply_apply,aux]
    change (2 : ℂ) • (0 + (((1/2 : ℝ) : ℂ)) • y) = (((1/2 : ℝ) : ℂ)) • (0 : E.F x) + y
    rw [zero_add,← mul_smul]
    norm_num
  · intro x z hz
    exact ⟨fun _ _ _ => (funext fun j => Fin.elim0 j),fun y => ⟨0,(funext fun j => Fin.elim0 j)⟩⟩
  intro x z hz
  rw [← sub_smul]
  have hn : z - 2 ≠ 0 := sub_ne_zero.mpr (by intro e; subst z; norm_num at hz)
  exact (LinearEquiv.smulOfNeZero ℂ (E.F x) _ hn).bijective

lemma scalarPiece (E : RealBundle t) :
    Nonempty (Piece (Ops.ident E) (nilMap E E) E) := by
  refine ⟨⟨trivial t 0,removeZero E,0,fun _ => 0,fun _ => 0,le_rfl,zero_lt_one,
    ?_,?_,?_,?_⟩⟩
  · intro x y
    exact ⟨y,by change y + ((0 : ℝ) : ℂ) • (0 : E.F x) = y; simp⟩
  · intro x
    apply LinearMap.ext
    intro y
    change (0 : E.F x) = ((0 : ℝ) : ℂ) • y + 0
    simp
  · intro x z hz
    rw [sub_zero]
    have hn : z ≠ 0 := by intro e; subst z; norm_num at hz
    exact (LinearEquiv.smulOfNeZero ℂ (E.F x) _ hn).bijective
  intro x z hz
  exact ⟨fun _ _ _ => (funext fun j => Fin.elim0 j),fun y => ⟨0,(funext fun j => Fin.elim0 j)⟩⟩

lemma zeroClass (t : Action X) : ofBundle t (trivial t 0) = 0 := by
  have h := (of_sum (trivial t 0) (trivial t 0)).symm.trans (of_iso (dropZero (trivial t 0)))
  exact add_right_cancel (h.trans (zero_add _).symm)

lemma regComp {a : Coeff E n} (ha : Valid a) : Regular (leading E n) (trailing a) := by
  intro x w
  have eq : (w : ℂ) • (leading E n).m x + (trailing a).m x = pencil a x w :=
    LinearMap.ext (evalComp a x w)
  rw [eq]
  exact companionRegular a x w (ha x w)

def moved (i j : Iso V W) (A : Morph V V) :=
  Ops.comp (Ops.ofIso j) (Ops.comp A (Ops.ofIso (isoSymm i)))

/-- Interpolate to a block pencil after choosing input and output frames.
The kernel condition guarantees regularity all along the interpolation. -/
lemma compareSum {L M : Morph F F} (a : Piece A B P) (b : Piece C D Q)
    (c : Piece L M R) (ha : Regular A B) (hb : Regular C D)
    (i j : Iso F (directSum V W))
    (h : ∀ x w (s : I) v, (1-(s.val : ℂ)) • j.e x (ev L M x w v) +
      (s.val : ℂ) • (show (directSum V W).F x from (ev A B x w (i.e x v).1,ev C D x w (i.e x v).2)) = 0 → v = 0) :
    ofBundle t R = ofBundle t P + ofBundle t Q := by
  obtain ⟨U,⟨u⟩⟩ := existsPiece (regularSum ha hb)
  have m : Nonempty (Piece (moved i j L) (moved i j M) R) := by
    apply transportPiece c i j
    intro x w v
    change j.e x ((w : ℂ) • L.m x v + M.m x v) =
      (w : ℂ) • j.e x (L.m x ((i.e x).symm (i.e x v))) + j.e x (M.m x ((i.e x).symm (i.e x v)))
    rw [LinearEquiv.symm_apply_apply,map_add,map_smul]
  refine Eq.trans (straight m.some u ?_) (sumClass a b u)
  intro x w s y hy
  obtain ⟨v,rfl⟩ := (i.e x).surjective y
  have he : ev (moved i j L) (moved i j M) x w (i.e x v) = j.e x (ev L M x w v) := by
    change (w : ℂ) • j.e x (L.m x ((i.e x).symm (i.e x v))) + j.e x (M.m x ((i.e x).symm (i.e x v))) =
      j.e x ((w : ℂ) • L.m x v + M.m x v)
    rw [LinearEquiv.symm_apply_apply,map_add,map_smul]
  rw [he] at hy
  rw [h x w s v hy,map_zero]


def pad (a : Coeff E n) : Coeff E (n+1) := Fin.snoc a (nilMap E E)
def shift (a : Coeff E n) : Coeff E (n+1) := Fin.cons (nilMap E E) a

lemma padPoly (a : Coeff E n) (x) (w) : poly (pad a) x w = poly a x w := by
  unfold poly
  rw [Fin.sum_univ_castSucc]
  simp [pad,nilMap]

lemma shiftPoly (a : Coeff E n) (x) (w : Circle) :
    poly (shift a) x w = (w : ℂ) • poly a x w := by
  unfold poly
  rw [Fin.sum_univ_succ,Finset.smul_sum]
  simp [shift,nilMap,pow_succ',mul_smul]

lemma row (a : Coeff E n) (x) (w : Circle) (v : Tuple E n x) (i : Fin n) :
    pencil a x w v i.castSucc = v i.castSucc - (w : ℂ) • v i.succ := by simp [pencil]

lemma lastRow (a : Coeff E n) (x) (w : Circle) (v : Tuple E n x) :
    pencil a x w v (Fin.last n) = ∑ i, (a i.rev).m x (v i) := by
  simp [pencil,LinearMap.sum_apply]

lemma padTail (a : Coeff E n) (x) (w : Circle) (v : Tuple E (n+1) x) (j : Fin (n+1)) :
    pencil (pad a) x w v j.succ = pencil a x w (fun i => v i.succ) j := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [Fin.succ_last,lastRow,lastRow,Fin.sum_univ_succ]
    simp [pad,Fin.rev_succ,nilMap]
  · rw [Fin.succ_castSucc,row,row]; rfl

lemma shiftLast (a : Coeff E n) (x) (w : Circle) (v : Tuple E (n+1) x) :
    pencil (shift a) x w v (Fin.last (n+1)) =
      pencil a x w (fun i => v i.castSucc) (Fin.last n) := by
  rw [lastRow,lastRow,Fin.sum_univ_castSucc]
  simp [shift,Fin.rev_castSucc,nilMap]

def takeHead (E : RealBundle t) (n : ℕ) :
    Iso (tuples E (n+1)) (directSum E (tuples E n)) :=
  isoOfBijective {
    m x := (BottInverse.separate (E.F x) (n+1)).toLinearMap
    real _ _ := rfl
    cont i j v := ((E.changeChart i j (v 0)).mono (fun _ h => ⟨h.1,h.2.1⟩)).prodMk
      (continuousOn_pi.mpr fun l => (E.changeChart i j (v l.succ)).mono
        (fun _ h => ⟨h.1,h.2.2⟩)) }
    (fun x => (BottInverse.separate (E.F x) (n+1)).bijective)

def takeLast (E : RealBundle t) (n : ℕ) :
    Iso (tuples E (n+1)) (directSum (tuples E n) E) :=
  isoOfBijective {
    m x := (BottInverse.splitLast (E.F x) (n+1)).toLinearMap
    real _ _ := rfl
    cont i j v := (continuousOn_pi.mpr fun l : Fin (n+1) =>
        (E.changeChart i j (v l.castSucc)).mono (fun _ h => ⟨h.1,h.2.1⟩)).prodMk
      ((E.changeChart i j (v (Fin.last (n+1)))).mono (fun _ h => ⟨h.1,h.2.2⟩)) }
    (fun x => (BottInverse.splitLast (E.F x) (n+1)).bijective)


def swapRows (E : RealBundle t) (n : ℕ) : Iso (tuples E (n+1)) (tuples E (n+1)) :=
  let p := Equiv.swap (Fin.last n).castSucc (Fin.last (n+1))
  isoOfBijective {
    m x := LinearMap.pi fun j => LinearMap.proj (p j)
    real _ _ := rfl
    cont i j v := continuousOn_pi.mpr fun l => E.changeChart i j (v (p l)) }
    (fun x => (LinearEquiv.piCongrLeft' ℂ (fun _ : Fin (n+2) => E.F x) p.symm).bijective)

def negIso (E : RealBundle t) : Iso E E :=
  isoOfBijective (scale (-1) (Ops.ident E)) (fun x => by
    change Function.Bijective (fun y : E.F x => ((-1 : ℝ) : ℂ) • y)
    simp; exact neg_involutive.bijective)

/-- For the companion of zq, swap the final two equations and negate the last
one. The last equation then deforms to an isolated scalar z block. -/
def outRows (E : RealBundle t) (n : ℕ) :=
  isoTrans (swapRows E n) (isoTrans (takeLast E n) (sumIso (isoRefl _) (negIso E)))

lemma padClass {a : Coeff E n} (ha : Valid a) (p : Minus a P) (q : Minus (pad a) Q) :
    ofBundle t Q = ofBundle t P := by
  have hr : Regular (nilMap E E) (Ops.ident E) := by
    intro x w
    change Function.Bijective (fun v : E.F x => (w : ℂ) • (0 : E.F x) + v)
    simp; exact Function.bijective_id
  refine (compareSum (constantPiece E).some p q hr (regComp ha)
    (takeHead E n) (takeHead E n) ?_).trans (by rw [zeroClass,zero_add])
  intro x w s v hv
  rw [evalComp,evalComp] at hv
  have hz : pencil a x w (fun i => v i.succ) = 0 := by
    funext j
    have e := congrArg (fun y : (directSum E (tuples E n)).F x => y.2 j) hv
    change (1-(s.val : ℂ)) • pencil (pad a) x w v j.succ + (s.val : ℂ) •
      pencil a x w (fun i => v i.succ) j = 0 at e
    rwa [padTail,← add_smul,sub_add_cancel,one_smul] at e
  have z := (companionRegular a x w (ha x w)).1 (hz.trans (map_zero _).symm)
  funext j
  refine Fin.cases ?_ (fun i => congrFun z i) j
  have e := congrArg (fun y : (directSum E (tuples E n)).F x => y.1) hv
  change (1-(s.val : ℂ)) • pencil (pad a) x w v (0 : Fin (n+1)).castSucc + (s.val : ℂ) •
      ((w : ℂ) • (0 : E.F x) + v 0) = 0 at e
  have h0 : v (0 : Fin (n+1)).succ = 0 := congrFun z 0
  rw [row,h0] at e
  change v 0 = (0 : E.F x)
  simpa only [row,h0,smul_zero,zero_add,sub_zero,Fin.castSucc_zero,← add_smul,
    sub_add_cancel,one_smul] using e


lemma shiftClass {a : Coeff E n} (ha : Valid a) (p : Minus a P) (q : Minus (shift a) Q) :
    ofBundle t Q = ofBundle t P + ofBundle t E := by
  have hr : Regular (Ops.ident E) (nilMap E E) := by
    intro x w
    change Function.Bijective (fun v : E.F x => (w : ℂ) • v + 0)
    simp only [add_zero]
    exact (LinearEquiv.smulOfNeZero ℂ (E.F x) _ w.coe_ne_zero).bijective
  apply compareSum p (scalarPiece E).some q (regComp ha) hr (takeLast E n) (outRows E n)
  intro x w s v hv
  rw [evalComp,evalComp] at hv
  let r := Equiv.swap (Fin.last n).castSucc (Fin.last (n+1))
  have hz : pencil a x w (fun i => v i.castSucc) = 0 := by
    funext j
    have e := congrArg (fun y : (directSum (tuples E n) E).F x => y.1 j) hv
    change (1-(s.val : ℂ)) • pencil (shift a) x w v (r j.castSucc) + (s.val : ℂ) •
      pencil a x w (fun i => v i.castSucc) j = 0 at e
    have he : pencil (shift a) x w v (r j.castSucc) =
        pencil a x w (fun i => v i.castSucc) j := by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [show r (Fin.last n).castSucc = _ from Equiv.swap_apply_left _ _,shiftLast]
      · have h : r i.castSucc.castSucc = i.castSucc.castSucc :=
          Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
        rw [h,row,row,Fin.succ_castSucc]
    rwa [he,← add_smul,sub_add_cancel,one_smul] at e
  have z := (companionRegular a x w (ha x w)).1 (hz.trans (map_zero _).symm)
  funext j
  refine Fin.lastCases ?_ (fun i => congrFun z i) j
  have e := congrArg (fun y : (directSum (tuples E n) E).F x => y.2) hv
  change (1-(s.val : ℂ)) • (((-1 : ℝ) : ℂ) • pencil (shift a) x w v (r (Fin.last (n+1)))) +
    (s.val : ℂ) • ((w : ℂ) • v (Fin.last (n+1)) + 0) = 0 at e
  have h0 : v (Fin.last n).castSucc = 0 := congrFun z _
  rw [show r (Fin.last (n+1)) = _ from Equiv.swap_apply_right _ _,row,h0,Fin.succ_last,
    zero_sub,Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul,neg_neg,add_zero,← add_smul,
    sub_add_cancel,one_smul] at e
  exact (smul_eq_zero.mp e).resolve_left w.coe_ne_zero


lemma sameDegree {a b : Coeff E n} (ha : Valid a) (p : Minus a P) (q : Minus b Q)
    (he : ∀ x w, poly a x w = poly b x w) : ofBundle t P = ofBundle t Q := by
  apply straight p q
  intro x w s v h
  rw [evalComp,evalComp] at h
  change (1-(s.val : ℂ)) • (pencil a x w v : Tuple E n x) + (s.val : ℂ) • pencil b x w v = (0 : Tuple E n x) at h
  change v = (0 : Tuple E n x)
  have step (i : Fin n) : v i.castSucc = (w : ℂ) • v i.succ := by
    have e := congrFun h i.castSucc
    simpa only [Pi.add_apply,Pi.smul_apply,row,← add_smul,sub_add_cancel,
      one_smul,Pi.zero_apply,sub_eq_zero] using e
  have recu (i : Fin (n+1)) : v i.rev = (w : ℂ)^i.val • v (Fin.last n) := by
    induction i using Fin.induction with
    | zero => simp
    | succ i hi =>
      rw [Fin.rev_succ,step,← Fin.rev_castSucc,hi,Fin.val_succ,pow_succ',mul_smul]
      rfl
  have last (c : Coeff E n) :
      pencil c x w v (Fin.last n) = poly c x w (v (Fin.last n)) := by
    rw [lastRow]
    simp only [poly,LinearMap.sum_apply,LinearMap.smul_apply]
    symm
    exact Fintype.sum_equiv Fin.revPerm _ _ (fun i => by simp [recu])
  have e := congrFun h (Fin.last n)
  simp only [Pi.add_apply,Pi.smul_apply,last,← he,← add_smul,sub_add_cancel,
    one_smul,Pi.zero_apply] at e
  have hz := (ha x w).1 (e.trans (map_zero _).symm)
  funext i
  simpa [hz] using recu i.rev

lemma extendTo {a : Coeff E n} (ha : Valid a) (p : Minus a P) (h : n ≤ k) :
    ∃ b : Coeff E k, ∃ Q, Nonempty (Minus b Q) ∧ ofBundle t Q = ofBundle t P ∧
      ∀ x w, poly b x w = poly a x w := by
  induction k,h using Nat.le_induction with
  | base => exact ⟨a,P,⟨p⟩,rfl,fun _ _ => rfl⟩
  | succ k _ ih =>
    obtain ⟨b,Q,⟨q⟩,eq,hb⟩ := ih
    have hv : Valid b := fun x w => by rw [hb]; exact ha x w
    obtain ⟨R,⟨r⟩⟩ := minusExists (a := pad b) (fun x w => by rw [padPoly]; exact hv x w)
    exact ⟨pad b,R,⟨r⟩,(padClass hv q r).trans eq,fun x w => (padPoly b x w).trans (hb x w)⟩

lemma equalPoly {a : Coeff E n} {b : Coeff E k} (ha : Valid a) (p : Minus a P)
    (q : Minus b Q) (he : ∀ x w, poly b x w = poly a x w) :
    ofBundle t Q = ofBundle t P := by
  have hb : Valid b := fun x w => by rw [he]; exact ha x w
  obtain ⟨c,U,⟨u⟩,hu,hc⟩ := extendTo ha p (le_max_left n k)
  obtain ⟨d,V,⟨v⟩,hv,hd⟩ := extendTo hb q (le_max_right n k)
  exact hv.symm.trans ((sameDegree (fun x w => by rw [hd]; exact hb x w) v u
    (fun x w => by rw [hd,hc,he])).trans hu)

lemma shiftValid {a : Coeff E n} (ha : Valid a) : Valid (shift a) := by
  intro x w
  rw [shiftPoly]
  exact (LinearEquiv.smulOfNeZero ℂ (E.F x) _ w.coe_ne_zero).bijective.comp (ha x w)

theorem degrees : RealPencilSpec.degreesType.{u} := by
  intro X _ _ _ t E n k a c P R hp hr ha
  obtain ⟨p⟩ := fromInner hp
  obtain ⟨r⟩ := fromInner hr
  refine ⟨equalPoly ha p r,fun h => ?_⟩
  obtain ⟨Q,⟨q⟩⟩ := minusExists (shiftValid ha)
  exact (equalPoly (shiftValid ha) q r (fun x w => by rw [shiftPoly,h])).trans (shiftClass ha p q)


lemma laurentValid {a : Coeff E n} {m : ℕ} (h : Loop (laurent m a)) : Valid a := by
  intro x w
  have he : poly a x w = (w : ℂ)^m • laurent m a x w := by
    rw [laurent,smul_inv_smul₀ (pow_ne_zero _ w.coe_ne_zero)]
  rw [he]
  exact (LinearEquiv.smulOfNeZero ℂ (E.F x) _ (pow_ne_zero m w.coe_ne_zero)).bijective.comp
    (h.1 x w)

/-- A Laurent presentation at fixed denominator exponent and polynomial degree. -/
def At (f : Maps E) (y : KR0 t) (m n : ℕ) : Prop :=
  ∃ a : Coeff E n, ∃ P, Nonempty (Minus a P) ∧ laurent m a = f ∧
    ofBundle t P - m • ofBundle t E = y

variable {f g : Maps E} {y z : KR0 t} {m l : ℕ}

lemma At.padTo (a : At f y m n) (h : Loop f) (le : n ≤ k) : At f y m k := by
  obtain ⟨a,P,⟨p⟩,rfl,rfl⟩ := a
  obtain ⟨b,Q,q,hq,hb⟩ := extendTo (laurentValid h) p le
  exact ⟨b,Q,q,by funext x w; rw [laurent,laurent,hb],by rw [hq]⟩

lemma At.shiftTo (a : At f y m n) (h : Loop f) (le : m ≤ l) : ∃ k, At f y l k := by
  induction l,le using Nat.le_induction with
  | base => exact ⟨n,a⟩
  | succ l _ ih =>
    obtain ⟨d,b,Q,⟨q⟩,rfl,rfl⟩ := ih
    obtain ⟨R,⟨r⟩⟩ := minusExists (shiftValid (laurentValid h))
    refine ⟨d+1,shift b,R,⟨r⟩,?_,?_⟩
    · funext x w
      rw [laurent,laurent,shiftPoly,pow_succ',mul_inv_rev, mul_smul,
        inv_smul_smul₀ w.coe_ne_zero]
    rw [shiftClass (laurentValid h) q r,add_smul,one_smul]
    abel

lemma align (a : At f y m n) {g : Maps F} (b : At g z l k) (h : Loop f) (i : Loop g) :
    ∃ r d, At f y r d ∧ At g z r d := by
  obtain ⟨n',a'⟩ := a.shiftTo h (le_max_left m l)
  obtain ⟨k',b'⟩ := b.shiftTo i (le_max_right m l)
  exact ⟨_,_,a'.padTo h (le_max_left n' k'),b'.padTo i (le_max_right n' k')⟩

lemma At.unique (a : At f y m n) (b : At f z l k) (h : Loop f) : y = z := by
  obtain ⟨r,d,⟨c,P,⟨p⟩,rfl,rfl⟩,bb,Q,⟨q⟩,he,rfl⟩ := align a b h h
  have eq : ∀ x w, poly bb x w = poly c x w := by
    intro x w
    exact smul_right_injective _ (inv_ne_zero (pow_ne_zero r w.coe_ne_zero))
      (congrFun (congrFun he x) w)
  rw [equalPoly (laurentValid h) p q eq]

def slice (a : Coeff (cylE E) n) (s : I) : Coeff E n := fun j => {
  m x := (a j).m (x,s)
  real x := (a j).real (x,s)
  cont i k v := ((a j).cont (i,s) (k,s) v).comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ h => h) }

lemma pathEq {a : Coeff E n} {b : Coeff E k} (p : Minus a P) (q : Minus b Q)
    (h : PathOf (laurent m a) (laurent l b) false)
    (ha : Loop (laurent m a)) (hb : Loop (laurent l b)) :
    ofBundle t P - m • ofBundle t E = ofBundle t Q - l • ofBundle t E := by
  obtain ⟨r,d,c,h0,h1,hc⟩ := (RealLaurent.approximation E).2 _ _ _ _ a b h
  have hv := laurentValid hc
  obtain ⟨U,⟨u⟩⟩ := minusExists (a := slice c 0) (fun x w => hv (x,0) w)
  obtain ⟨V,⟨v⟩⟩ := minusExists (a := slice c 1) (fun x w => hv (x,1) w)
  have eq := invariant (E := tuples E d) (regComp hv) u v (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  exact (At.unique ⟨a,P,⟨p⟩,rfl,rfl⟩
    (m := m) (n := n) (l := r) (k := d)
    ⟨slice c 0,U,⟨u⟩,funext fun x => funext (h0 x),rfl⟩ ha).trans
    ((congrArg (fun y => y - r • ofBundle t E) eq).trans
      (At.unique (m := r) (n := d) (l := l) (k := k)
        ⟨slice c 1,V,⟨v⟩,funext fun x => funext (h1 x),rfl⟩ ⟨b,Q,⟨q⟩,rfl,rfl⟩ hb))


def rowsIso (e : Fin (n+1) → Iso E F) : Iso (tuples E n) (tuples F n) where
  e x := LinearEquiv.piCongrRight fun j => (e j).e x
  intertwine x v := funext fun j => (e j).intertwine x (v j)
  continuous i j v := continuousOn_pi.mpr fun k => (e k).continuous i j (v k)
  inverse i j v := continuousOn_pi.mpr fun k => (e k).inverse i j (v k)

def transfer (i j : Iso E F) (a : Coeff F n) : Coeff E n :=
  fun k => Ops.comp (Ops.ofIso (isoSymm j)) (Ops.comp (a k) (Ops.ofIso i))

lemma transferPiece (i j : Iso E F) {a : Coeff F n} (p : Minus a P) :
    Nonempty (Minus (transfer i j a) P) := by
  let e : Fin (n+1) → Iso F E := Fin.snoc (fun _ => isoSymm i) (isoSymm j)
  apply transportPiece p (rowsIso fun _ => isoSymm i) (rowsIso e)
  intro x w v
  rw [evalComp,evalComp]
  funext k
  change (e k).e x (pencil a x w v k) =
    pencil (transfer i j a) x w (fun l => (i.e x).symm (v l)) k
  refine Fin.lastCases ?_ (fun l => ?_) k
  · rw [lastRow,lastRow,map_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp only [e,Fin.snoc_last]
    change (j.e x).symm ((a l.rev).m x (v l)) =
      (j.e x).symm ((a l.rev).m x (i.e x ((i.e x).symm (v l))))
    rw [LinearEquiv.apply_symm_apply]
  simp only [e,Fin.snoc_castSucc,row,map_sub,map_smul]
  rfl

lemma transferEval (i j : Iso E F) (a : Coeff F n) (m : ℕ) (x) (w : Circle) (v : E.F x) :
    laurent m (transfer i j a) x w v = (j.e x).symm (laurent m a x w (i.e x v)) := by
  simp only [laurent,poly,LinearMap.smul_apply,LinearMap.sum_apply,map_sum,map_smul]
  rfl

open RealClutch FamilyLoops
open BottSpec (disk boundary)
variable {H G : RealBundle (prod t)}

/-- Contract both disk comparisons to the point 1. For unnormalized loops the
two limiting frame changes can differ, so both enter the transferred polynomial. -/
lemma frames {a : Coeff F n} (h : Loop (laurent m a)) (d : Clutch f H)
    (g : Clutch (laurent m a) G) (k : Iso H G) :
    ∃ i j : Iso E F, PathOf f (laurent m (transfer i j a)) false := by
  obtain ⟨l,r,hl⟩ := d
  obtain ⟨u,v,hu⟩ := g
  let b := comparison r v k
  let c := comparison l u k
  let p := isoTrans (sweepIso b) (isoTrans (constIso h) (isoSymm (sweepIso c)))
  have formula (x : X) (s : I) (w : Circle) (y : E.F x) (d : disk false) (e : disk true)
      (hd : sweepBoundary false s w = d) (he : sweepBoundary true s w = e) :
      p.e ((x,s),w) y = (c.e (x,d)).symm (laurent m a x w (b.e (x,e) y)) := by
    subst d e
    rfl
  refine ⟨atOne b,atOne c,_,isLoop p,?_,?_,by simp⟩
  · intro x w
    apply LinearMap.ext
    intro y
    refine (formula x 0 w y (boundary false w) (boundary true w) ?_ ?_).trans ?_
    · rw [sweepBoundary,unitInterval.symm_zero,diskEnd]
    · rw [sweepBoundary,unitInterval.symm_zero,diskEnd]
    apply (c.e (x,boundary false w)).injective
    rw [LinearEquiv.apply_symm_apply]
    apply (u.e (x,boundary false w)).injective
    refine (hu x w (b.e (x,boundary true w) y)).symm.trans ?_
    exact ((v.e (x,boundary true w)).apply_symm_apply
      (k.e (x,↑(BottSpec.z w)) (r.e (x,boundary true w) y))).trans
      ((congrArg (k.e (x,↑(BottSpec.z w))) (hl x w y)).trans
        ((u.e (x,boundary false w)).apply_symm_apply _).symm)
  intro x w
  apply LinearMap.ext
  intro y
  refine (formula x 1 w y (boundary false 1) (boundary true 1) ?_ ?_).trans
    (transferEval (atOne b) (atOne c) a m x w y).symm
  · rw [sweepBoundary,unitInterval.symm_one,diskStart]
  · rw [sweepBoundary,unitInterval.symm_one,diskStart]


lemma pathEnd {f g : Maps E} (h : PathOf f g false) : Loop g := by
  obtain ⟨a,ha,_,h1,_⟩ := h
  have eq : g = fun x w => a (x,1) w := funext fun x => funext fun w => (h1 x w).symm
  rw [eq]
  refine ⟨fun x => ha.1 (x,1),fun x => ha.2.1 (x,1),?_⟩
  intro i j v
  exact (ha.2.2 (i,1) (j,1) v).comp
    ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn (fun _ h => h)

/-- Coordinates of a bundle presented by a Laurent transition function. -/
def Rep (H : RealBundle (prod t)) (c : KR0 t × KR0 t) :=
  ∃ (E : RealBundle t) (f : Maps E), Loop f ∧ Clutch f H ∧
    ofBundle t E = c.1 ∧ ∃ m n, At f c.2 m n

lemma repUnique {c d : KR0 t × KR0 t} (aa : Rep H c) (bb : Rep G d) (e : Iso H G) :
    c = d := by
  obtain ⟨E,_,hf,h,hc,m,n,a,P,⟨p⟩,rfl,hy⟩ := aa
  obtain ⟨F,_,hg,g,hd,l,k,b,Q,⟨q⟩,rfl,hz⟩ := bb
  obtain ⟨i,j,u⟩ := frames hg h g e
  apply Prod.ext
  · exact hc.symm.trans ((of_iso i).trans hd)
  rw [← hy,← hz,← of_iso i]
  exact pathEq p (transferPiece i j q).some u hf (pathEnd u)

lemma represent {a : Coeff E n} (d : Clutch f H) (h : PathOf f (laurent m a) false)
    (p : Minus a P) : Rep H (ofBundle t E,ofBundle t P - m • ofBundle t E) := by
  have hl := pathEnd h
  obtain ⟨G,g⟩ := glue hl
  obtain ⟨e⟩ := forward d g (isoRefl E) h
  obtain ⟨l,r,k⟩ := g
  refine ⟨E,laurent m a,hl,⟨isoTrans l (pullIso (isoSymm e) (inc t false)),
    isoTrans r (pullIso (isoSymm e) (inc t true)),?_⟩,rfl,m,n,a,P,⟨p⟩,rfl,rfl⟩
  intro x w v
  exact congrArg (e.e (x,↑(BottSpec.z w))).symm (k x w v)

lemma repExists (H : RealBundle (prod t)) : ∃ c, Rep H c := by
  obtain ⟨E,f,h,_,d⟩ := (classification t).2.1 H
  obtain ⟨m,n,a,u⟩ := (RealLaurent.approximation E).1 f h
  obtain ⟨P,⟨p⟩⟩ := minusExists (laurentValid (pathEnd u))
  exact ⟨_,represent d u p⟩

def combine (a : Coeff E n) (b : Coeff F n) : Coeff (directSum E F) n :=
  fun i => sumMorph (a i) (b i)

def unzip (E F : RealBundle t) (n : ℕ) :
    Iso (tuples (directSum E F) n) (directSum (tuples E n) (tuples F n)) :=
  isoOfBijective {
    m x := (LinearMap.pi fun i => (LinearMap.fst ℂ (E.F x) (F.F x)).comp
      (LinearMap.proj i)).prod (LinearMap.pi fun i => (LinearMap.snd ℂ (E.F x) (F.F x)).comp
        (LinearMap.proj i))
    real _ _ := rfl
    cont i j v := (continuousOn_pi.mpr fun k : Fin (n+1) =>
      (E.changeChart i j (v k).1).mono (fun _ h => ⟨h.1.1,h.2.1⟩)).prodMk
        (continuousOn_pi.mpr fun k => (F.changeChart i j (v k).2).mono (fun _ h => ⟨h.1.2,h.2.2⟩)) }
    (fun _ => ⟨fun _ _ h => funext fun i => Prod.ext
      (congrFun (congrArg Prod.fst h) i) (congrFun (congrArg Prod.snd h) i),
      fun v => ⟨fun i => (v.1 i,v.2 i),rfl⟩⟩)


lemma combinedEval (a : Coeff E n) (b : Coeff F n) (m : ℕ) (x) (w : Circle)
    (v : (directSum E F).F x) :
    laurent m (combine a b) x w v = (laurent m a x w v.1,laurent m b x w v.2) := by
  simp only [laurent,poly,LinearMap.smul_apply,LinearMap.sum_apply]
  apply Prod.ext
  · change ((w : ℂ)^m)⁻¹ • (Ops.fst E F).m x (∑ i, (w : ℂ)^i.val • (combine a b i).m x v) = _
    rw [map_sum]
    simp only [map_smul]
    rfl
  change ((w : ℂ)^m)⁻¹ • (Ops.snd E F).m x (∑ i, (w : ℂ)^i.val • (combine a b i).m x v) = _
  rw [map_sum]
  simp only [map_smul]
  rfl

lemma combinedPiece {a : Coeff E n} {b : Coeff F n} (p : Minus a P) (q : Minus b Q)
    (r : Minus (combine a b) R) : ofBundle t R = ofBundle t P + ofBundle t Q := by
  apply sumClass p q
  apply Nonempty.some
  apply transportPiece r (unzip E F n) (unzip E F n)
  intro x w v
  rw [evalComp]
  change ((fun i => (pencil (combine a b) x w v i).1),
          (fun i => (pencil (combine a b) x w v i).2)) =
    (ev (leading E n) (trailing a) x w (fun i => (v i).1),
     ev (leading F n) (trailing b) x w (fun i => (v i).2))
  rw [evalComp,evalComp]
  apply Prod.ext
  · funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · change (Ops.fst E F).m x (pencil (combine a b) x w v (Fin.last n)) = _
      rw [lastRow,map_sum]
      exact (lastRow a x w (fun i => (v i).1)).symm
    · change (pencil (combine a b) x w v i.castSucc).1 = pencil a x w (fun i => (v i).1) i.castSucc
      rw [row,row]; rfl
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · change (Ops.snd E F).m x (pencil (combine a b) x w v (Fin.last n)) = _
    rw [lastRow,map_sum]
    exact (lastRow b x w (fun i => (v i).2)).symm
  · change (pencil (combine a b) x w v i.castSucc).2 = pencil b x w (fun i => (v i).2) i.castSucc
    rw [row,row]; rfl

lemma repSum {c d : KR0 t × KR0 t} (aa : Rep H c) (bb : Rep G d) :
    Rep (directSum H G) (c+d) := by
  obtain ⟨E,f,hf,h,hc,m,n,u⟩ := aa
  obtain ⟨F,g,hg,k,hd,l,j,v⟩ := bb
  obtain ⟨s,r,⟨a,P,⟨p⟩,rfl,hy⟩,b,Q,⟨q⟩,rfl,hz⟩ := align u v hf hg
  have hl : Loop (laurent s (combine a b)) := by
    have he : laurent s (combine a b) =
        fun x w => ((sumIso (asIso hf) (asIso hg)).e (x,w)).toLinearMap :=
      funext fun x => funext fun w => LinearMap.ext (combinedEval a b s x w)
    rw [he]
    exact isLoop (E := directSum E F) (sumIso (asIso hf) (asIso hg))
  obtain ⟨R,⟨r'⟩⟩ := minusExists (laurentValid hl)
  refine ⟨directSum E F,_,hl,?_,(of_sum E F).trans (congrArg₂ (· + ·) hc hd),
    s,r,combine a b,R,⟨r'⟩,rfl,?_⟩
  · obtain ⟨u₁,u₂,hu⟩ := h
    obtain ⟨v₁,v₂,hv⟩ := k
    refine ⟨sumIso u₁ v₁,sumIso u₂ v₂,?_⟩
    intro x w y
    rw [combinedEval]
    exact Prod.ext (hu x w y.1) (hv x w y.2)
  rw [combinedPiece p q r',of_sum,smul_add,Prod.snd_add,← hy,← hz]
  abel


lemma loopOfClutch (h : Clutch f H) : Loop f := by
  obtain ⟨l,r,d⟩ := h
  let a := isoTrans (restrictFrame r) (isoSymm (restrictFrame l))
  have he : f = fun x w => (a.e (x,w)).toLinearMap := by
    funext x w
    apply LinearMap.ext
    intro v
    apply (l.e (x,boundary false w)).injective
    exact (d x w v).symm.trans
      ((l.e (x,boundary false w)).apply_symm_apply (r.e (x,boundary true w) v)).symm
  rw [he]
  exact isLoop a

def unitCoeff (E : RealBundle t) : Coeff E 0 := fun _ => Ops.ident E

lemma unitPoly (E : RealBundle t) (x) (w) : poly (unitCoeff E) x w = 1 := by
  simp [poly,unitCoeff,Ops.ident]
  rfl

lemma unitPiece (E : RealBundle t) : Nonempty (Minus (unitCoeff E) (trivial t 0)) := by
  let e : Iso E (tuples E 0) := isoOfBijective {
    m x := LinearMap.pi fun _ => LinearMap.id
    real _ _ := rfl
    cont i j v := continuousOn_pi.mpr fun _ => E.changeChart i j v }
    (fun x => (LinearEquiv.funUnique (Fin 1) ℂ (E.F x)).symm.bijective)
  apply transportPiece (constantPiece E).some e e
  intro x w v
  rw [evalComp]
  funext j
  rw [show j = Fin.last 0 by apply Fin.ext; change j.val = 0; omega,lastRow]
  change (w : ℂ) • (0 : E.F x) + v = ∑ _ : Fin 1, v
  rw [Fin.sum_univ_one,smul_zero,zero_add]

lemma generators (d : Clutch (constLoop E) H) (g : Clutch (zLoop E) G) :
    Rep H (ofBundle t E,0) ∧ Rep G (ofBundle t E,ofBundle t E) := by
  have h : Valid (unitCoeff E) := by
    intro x w
    rw [unitPoly]
    exact Function.bijective_id
  obtain ⟨p⟩ := unitPiece E
  obtain ⟨Q,⟨q⟩⟩ := minusExists (shiftValid h)
  refine ⟨⟨E,_,loopOfClutch d,d,rfl,0,0,unitCoeff E,_,⟨p⟩,?_,?_⟩,
    ⟨E,_,loopOfClutch g,g,rfl,0,1,shift (unitCoeff E),_,⟨q⟩,?_,?_⟩⟩
  · funext x w; simp [laurent,unitPoly,constLoop]
  · simp [zeroClass]
  · funext x w; simp [laurent,shiftPoly,unitPoly,zLoop]
  · simp [shiftClass h p q,zeroClass]

theorem coordinates : RealIndexSpec.coordinatesType.{u} := by
  intro X _ _ _ t
  choose value hv using (repExists (t := t))
  have hi {H G : RealBundle (prod t)} (e : Iso H G) : value H = value G :=
    repUnique (hv H) (hv G) e
  have hs (H G : RealBundle (prod t)) : value (directSum H G) = value H + value G :=
    repUnique (hv _) (repSum (hv H) (hv G)) (isoRefl _)
  let R := liftKR value hi hs
  have he {H : RealBundle (prod t)} {c} (h : Rep H c) : R (ofBundle _ H) = c :=
    (liftKR_of value hi hs H).trans (repUnique (hv H) h (isoRefl _))
  refine ⟨R,?_,?_⟩
  · intro E D G d g
    exact ⟨he (generators d g).1,he (generators d g).2⟩
  intro E f D _ d m n a h P p
  exact he (represent d h (fromInner p).some)

end IndexGeometry.TOP05.RealIndex

