import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RealGeneration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealClutch
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealSpectrum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealLaurent

noncomputable section
namespace IndexGeometry.TOP05.RealGeneration
open RealSpec RealGluingSpec RealGluing RealPencilSpec RealClutch RealSpectrum unitInterval
open scoped ComplexConjugate
universe u
variable {X : Type u} [TopologicalSpace X] {t : Action X}
  {E F V : RealBundle t} {D G : RealBundle (prod t)} {f : Maps E} {g : Maps F}
set_option maxHeartbeats 800000

def block (f : Maps E) (g : Maps F) : Maps (directSum E F) :=
  fun x w => (f x w).prodMap (g x w)

lemma sumClutch (d : Clutch f D) (k : Clutch g G) :
    Clutch (block f g) (directSum D G) := by
  obtain ⟨l,r,h⟩ := d
  obtain ⟨a,b,s⟩ := k
  refine ⟨isoTrans (pullSum E F (dproj t false))
    (isoTrans (sumIso l a) (isoSymm (pullSum D G (inc t false)))),
    isoTrans (pullSum E F (dproj t true))
    (isoTrans (sumIso r b) (isoSymm (pullSum D G (inc t true)))),?_⟩
  intro x w v
  exact Prod.ext (h x w v.1) (s x w v.2)

lemma changeFrame (d : Clutch g D) (a b : Iso E F)
    (h : ∀ x w v, g x w (b.e x v) = a.e x (f x w v)) : Clutch f D := by
  obtain ⟨l,r,k⟩ := d
  refine ⟨isoTrans (pullIso a (dproj t false)) l,isoTrans (pullIso b (dproj t true)) r,?_⟩
  intro x w v
  exact (k x w (b.e x v)).trans (congrArg (l.e (x,BottSpec.boundary false w)) (h x w v))

lemma unique (d : Clutch f D) (k : Clutch f G) : ofBundle _ D = ofBundle _ G :=
  of_iso (same d k).some

def basic (b : Bool) (E : RealBundle t) : Maps E :=
  if b then zLoop E else constLoop E

lemma basicLoop (b : Bool) (E : RealBundle t) : Loop (basic b E) := by
  cases b
  · exact isLoop (isoRefl (loops E))
  change Loop (zLoop E)
  refine ⟨fun x w => ?_,?_,?_⟩
  · suffices h : Function.Injective (zLoop E x w) from ⟨h,LinearMap.injective_iff_surjective.mp h⟩
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    exact (smul_eq_zero.mp (show (w : ℂ) • v = 0 from hv)).resolve_left (Circle.coe_ne_zero w)
  · intro x w v
    change (↑w⁻¹ : ℂ) • E.lift x v = E.lift x ((w : ℂ) • v)
    rw [Circle.coe_inv_eq_conj,map_smulₛₗ]
  · intro i j v
    simp only [zLoop,LinearMap.smul_apply,Module.End.one_apply,map_smul]
    exact (continuous_subtype_val.comp continuous_snd).continuousOn.smul
      ((E.changeChart i j v).comp continuous_fst.continuousOn (fun _ h => h))

def value (b : Bool) (E : RealBundle t) := ofBundle _ (glue (basicLoop b E)).choose

lemma valueEq {b : Bool} (d : Clutch (basic b E) D) : value b E = ofBundle _ D :=
  unique (glue (basicLoop b E)).choose_spec d

lemma valueIso (b : Bool) (e : Iso E F) : value b E = value b F := by
  apply valueEq
  apply changeFrame (glue (basicLoop b F)).choose_spec e e
  cases b <;> simp [basic,constLoop,zLoop]

lemma valueSum (b : Bool) (E F : RealBundle t) :
    value b (directSum E F) = value b E + value b F := by
  unfold value
  rw [← of_sum]
  apply valueEq
  have h := sumClutch (glue (basicLoop b E)).choose_spec (glue (basicLoop b F)).choose_spec
  have e : basic b (directSum E F) = block (basic b E) (basic b F) := by
    funext x w
    apply LinearMap.ext
    intro v
    cases b <;> rfl
  rw [e]
  exact h

def basisMap (t : Action X) (b : Bool) : KR0 t →+ KR0 (prod t) :=
  liftKR (value b) (fun e => valueIso b e) (valueSum b)

lemma basisEq {b : Bool} (d : Clutch (basic b E) D) :
    basisMap t b (ofBundle t E) = ofBundle _ D :=
  (liftKR_of _ _ _ _).trans (valueEq d)

def total (t : Action X) : KR0 t × KR0 t →+ KR0 (prod t) :=
  (basisMap t false).coprod (basisMap t true - basisMap t false)

abbrev R (t : Action X) := (total t).range

lemma basicMem {b : Bool} (d : Clutch (basic b E) D) : ofBundle _ D ∈ R t := by
  rw [← basisEq d]
  cases b
  · exact ⟨(ofBundle t E,0),by simp [total]⟩
  · exact ⟨(ofBundle t E,ofBundle t E),by simp [total]⟩


lemma pathEq [CompactSpace X] [T2Space X] {q : Maps E} (d : Clutch f D) (k : Clutch q G) (h : PathOf f q false) :
    ofBundle _ D = ofBundle _ G :=
  of_iso (forward d k (isoRefl E) h).some

lemma endpoint {q : Maps E} (h : PathOf f q false) : Loop q := by
  obtain ⟨u,hu,_,h1,_⟩ := h
  rw [← show (fun x w => u (x,1) w) = q from funext fun x => funext (h1 x)]
  exact isLoop (pullIso (asIso hu) (show Map (circ t) (circ (cylinder t)) from
    ⟨⟨fun p => ((p.1,1),p.2),by fun_prop⟩,fun _ => rfl⟩))

def upper (E : RealBundle t) : Iso (cylE (directSum E E)) (cylE (directSum E E)) :=
  isoOfBijective (Ops.sub (Ops.ident _) (vary Subtype.val continuous_subtype_val
    (Ops.pair (Ops.snd E E) (Ops.sub (Ops.fst E E) (Ops.fst E E))))) (by
      intro p
      suffices h : Function.Injective (fun v : E.F p.1 × E.F p.1 =>
          v - (p.2.val : ℂ) • (v.2,v.1-v.1)) from
        ⟨h,LinearMap.injective_iff_surjective.mp h⟩
      rintro ⟨a,b⟩ ⟨c,d⟩ h
      simp [Prod.smul_mk,Prod.mk_sub_mk] at h
      obtain ⟨h,rfl⟩ := h
      simp_all)

def lower (E : RealBundle t) : Iso (cylE (directSum E E)) (cylE (directSum E E)) :=
  isoOfBijective (Ops.add (Ops.ident _) (vary Subtype.val continuous_subtype_val
    (Ops.pair (Ops.sub (Ops.snd E E) (Ops.snd E E)) (Ops.fst E E)))) (by
      intro p
      suffices h : Function.Injective (fun v : E.F p.1 × E.F p.1 =>
          v + (p.2.val : ℂ) • (v.2-v.2,v.1)) from
        ⟨h,LinearMap.injective_iff_surjective.mp h⟩
      rintro ⟨a,b⟩ ⟨c,d⟩ h
      simp [Prod.smul_mk,Prod.mk_add_mk] at h
      obtain ⟨rfl,h⟩ := h
      simp_all)

def rot (E : RealBundle t) := isoTrans (upper E) (isoTrans (lower E) (upper E))

lemma rotOne (x : X) (v : E.F x × E.F x) :
    (rot E).e (x,1) v = (-v.2,v.1) := by
  let a : ℂ := ((1 : I).val : ℂ)
  let u := v - a • (v.2,v.1-v.1)
  let l := u + a • (u.2-u.2,u.1)
  change l - a • (l.2,l.1-l.1) = _
  ext <;> simp [l,u,a]

lemma rotZero (x : X) (v : E.F x × E.F x) :
    (rot E).e (x,0) v = v := by
  let a : ℂ := ((0 : I).val : ℂ)
  let u := v - a • (v.2,v.1-v.1)
  let l := u + a • (u.2-u.2,u.1)
  change l - a • (l.2,l.1-l.1) = _
  simp [l,u,a]

lemma blockLoop (h : Loop f) (k : Loop g) : Loop (block f g) :=
  isLoop (E := directSum E F) (isoTrans (pullSum E F (show Map (circ t) t from
    ⟨ContinuousMap.fst,fun _ => rfl⟩)) (isoTrans (sumIso (asIso h) (asIso k))
      (isoSymm (pullSum E F (show Map (circ t) t from ⟨ContinuousMap.fst,fun _ => rfl⟩)))))

def shift (f : Maps E) : Maps E := fun x w => (w : ℂ) • f x w

lemma shiftLoop (h : Loop f) : Loop (shift f) :=
  isLoop (E := E) (isoTrans (asIso h) (asIso (basicLoop true E)))

variable [CompactSpace X] [T2Space X]

/-- Rotate between the two factors in diag(f,1) diag(z,1). At the end the
constant quarter turn can be absorbed into a disk frame. -/
lemma unshift (h : Loop f) (d : Clutch f D) (k : Clutch (shift f) G)
    (hk : ofBundle _ G ∈ R t) : ofBundle _ D ∈ R t := by
  obtain ⟨A,ha⟩ := glue (basicLoop false E)
  obtain ⟨B,hb⟩ := glue (basicLoop true E)
  let J : Iso (directSum E E) (directSum E E) := pullIso (rot E) (endMap t 1)
  let q : Maps (directSum E E) := fun x w =>
    (J.e x).toLinearMap.comp (block (zLoop E) f x w)
  have cq : Clutch q (directSum B D) := by
    apply changeFrame (sumClutch hb d) (isoSymm J) (isoRefl _)
    intro x w v
    exact ((J.e x).symm_apply_apply _).symm
  have p : PathOf (block (shift f) (basic false E)) q false := by
    let H := isoTrans (constIso (blockLoop (basicLoop true E) (basicLoop false E)))
      (isoTrans (pullIso (rot E) (show Map (circ (cylinder t)) (cylinder t) from
        ⟨ContinuousMap.fst,fun _ => rfl⟩)) (constIso (blockLoop h (basicLoop false E))))
    refine ⟨_, isLoop (E := cylE (directSum E E)) H,?_,?_,by simp⟩
    · intro x w
      apply LinearMap.ext
      intro v
      change block f (constLoop E) x w ((rot E).e (x,0) ((w : ℂ) • v.1,v.2)) =
        ((w : ℂ) • f x w v.1,v.2)
      erw [rotZero]
      exact Prod.ext (map_smul (f x w) (w : ℂ) v.1) rfl
    · intro x w
      apply LinearMap.ext
      intro v
      change block f (constLoop E) x w ((rot E).e (x,1) ((w : ℂ) • v.1,v.2)) =
        (rot E).e (x,1) ((w : ℂ) • v.1,f x w v.2)
      erw [rotOne,rotOne]
      exact Prod.ext (map_neg (f x w) v.2) rfl
  have eq := pathEq (sumClutch k ha) cq p
  rw [of_sum,of_sum] at eq
  have m := (R t).add_mem hk (basicMem ha)
  rw [eq] at m
  simpa [add_comm] using (R t).sub_mem m (basicMem hb)

/-- Separate the last coordinate, where the polynomial acts at time zero. -/
def cut (E : RealBundle t) (n : ℕ) :
    Morph (tuples E (n+1)) (directSum (tuples E n) E) where
  m x := (LinearMap.pi fun i : Fin (n+1) =>
    (LinearMap.proj i.castSucc : Tuple E (n+1) x →ₗ[ℂ] E.F x)).prod
      (LinearMap.proj (Fin.last (n+1)))
  real _ _ := rfl
  cont i j v := by
    apply ContinuousOn.prodMk
    · exact continuousOn_pi.mpr fun (k : Fin (n+1)) =>
      (E.changeChart i j (v k.castSucc)).mono (fun _ h => ⟨h.1,h.2.1⟩)
    · exact ((E.changeChart i j (v (Fin.last (n+1)))).mono (fun _ h => ⟨h.1,h.2.2⟩))

def cutIso (E : RealBundle t) (n : ℕ) :
    Iso (tuples E (n+1)) (directSum (tuples E n) E) :=
  isoOfBijective (cut E n) (by
    intro x
    constructor
    · intro u v h
      funext k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · exact congrArg Prod.snd h
      · exact congrFun (congrArg Prod.fst h) i
    · intro v
      refine ⟨(fun i => Fin.lastCases v.2 v.1 i : Tuple E (n+1) x),Prod.ext ?_ ?_⟩
      · funext i
        change (Fin.lastCases (motive := fun _ => E.F x) v.2 v.1 i.castSucc) = v.1 i
        erw [Fin.lastCases_castSucc]
      · change (Fin.lastCases (motive := fun _ => E.F x) v.2 v.1 (Fin.last (n+1))) = v.2
        erw [Fin.lastCases_last])

variable {n : ℕ} {a : Coeff E n}

def toRealization (L : Realization a V) : Iso (tuples E n) V where
  e := L.c
  intertwine := L.real
  continuous := L.cont
  inverse i j v := continuousOn_pi.mpr (L.back i j v)

/-- Both the right normalization of the pencil and the invertible outer
block are changes of disk frame. The inner block has transition z. -/
lemma pencilMem (a : Coeff E n) (ha : ∀ x w, Function.Bijective (poly a x w))
    (d : Clutch (E := tuples E n) (pencil a) D) : ofBundle _ D ∈ R t := by
  obtain ⟨V,L,P,Q,e,g,split,c,path⟩ := spectral a ha
  obtain ⟨r,b,_,_,_,_,_,ho⟩ := split
  have hg (x : X) : Function.Bijective (g.m x) := by
    have h := ho x 0 (by simp)
    simp only [zero_smul,zero_sub] at h
    exact ⟨fun u v he => h.1 (congrArg Neg.neg he),fun v => by
      obtain ⟨u,hu⟩ := h.2 (-v)
      exact ⟨u,neg_injective hu⟩⟩
  obtain ⟨A,ha'⟩ := glue (basicLoop true P)
  obtain ⟨B,hb⟩ := glue (basicLoop false Q)
  suffices eq : ofBundle _ D = ofBundle _ (directSum A B) by
    rw [eq,of_sum]
    exact (R t).add_mem (basicMem ha') (basicMem hb)
  refine pathEq ?_ ?_ path
  · let i := isoSymm (toRealization L)
    apply changeFrame d i (isoTrans c i)
    intro x w v
    apply (L.c x).injective
    change L.c x (pencil a x w ((L.c x).symm (c.e x v))) =
      L.c x ((L.c x).symm (((w : ℂ) • L.A.m x + L.B.m x) (c.e x v)))
    rw [← L.eqn,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    rfl
  · apply changeFrame (sumClutch ha' hb) (isoSymm e)
      (isoTrans (isoSymm e) (sumIso (isoRefl P) (isoOfBijective g hg)))
    intro x w v
    erw [LinearEquiv.conj_apply_apply]
    change _ = (e.e x).symm (e.e x _)
    erw [LinearEquiv.symm_apply_apply]
    rfl

lemma polyMem (companion : companionType.{u}) (a : Coeff E n)
    (ha : ∀ x w, Function.Bijective (poly a x w)) (d : Clutch (poly a) D) :
    ofBundle _ D ∈ R t := by
  cases n with
  | zero =>
    have eq (x : X) (w : Circle) : poly a x w = (a 0).m x := by simp [poly]
    have h (x : X) : Function.Bijective ((a 0).m x) := eq x 1 ▸ ha x 1
    apply basicMem (b := false) (E := E)
    apply changeFrame d (isoOfBijective (a 0) h) (isoRefl E)
    intro x w v
    rw [eq]
    rfl
  | succ n =>
    obtain ⟨u,hu,h1,hs,hl,hr,hc⟩ := companion a ha
    let T := tuples E (n+1)
    let q : Maps T := u 0
    have path : PathOf (E := T) q (pencil a) false := by
      refine ⟨fun p => u p.2 p.1,⟨fun p => hu p.2 p.1,?_,?_⟩,
        fun _ _ => rfl,h1,by simp⟩
      · intro p w v
        exact funext (hr p.2 p.1 w v)
      · intro i j v
        exact continuousOn_pi.mpr (hc i.1 j.1 v)
    obtain ⟨G,hG⟩ := glue (endpoint path)
    obtain ⟨A,hA⟩ := glue (basicLoop false (tuples E n))
    have hq : Clutch q (directSum A D) := by
      apply changeFrame (sumClutch hA d) (cutIso E n) (cutIso E n)
      intro x w v
      exact Prod.ext (funext fun i => (hs x w v i).symm) (hl x w v).symm
    have eq := pathEq hq hG path
    have m := pencilMem a ha hG
    rw [← eq,of_sum] at m
    simpa [add_comm] using (R t).sub_mem m (basicMem hA)

lemma laurentMem (companion : companionType.{u}) (m : ℕ) (a : Coeff E n)
    (h : Loop (laurent m a)) (d : Clutch (laurent m a) D) : ofBundle _ D ∈ R t := by
  induction m generalizing D with
  | zero =>
    have e : laurent 0 a = poly a := by funext x w; simp [laurent]
    rw [e] at h d
    exact polyMem companion a h.1 d
  | succ m ih =>
    have e : shift (laurent (m+1) a) = laurent m a := by
      funext x w
      simp only [shift,laurent,smul_smul,pow_succ,mul_inv_rev]
      rw [← mul_assoc,mul_inv_cancel₀ (Circle.coe_ne_zero w),one_mul]
    have l := shiftLoop h
    obtain ⟨G,k⟩ := glue l
    apply unshift h d k
    rw [e] at l k
    exact ih l k

lemma generated (companion : companionType.{u}) (D : RealBundle (prod t)) :
    ofBundle _ D ∈ R t := by
  obtain ⟨E,f,h,_,d⟩ := presentation D
  obtain ⟨m,n,a,p⟩ := (RealLaurent.approximation E).1 f h
  obtain ⟨G,k⟩ := glue (endpoint p)
  rw [pathEq d k p]
  exact laurentMem companion m a (endpoint p) k

theorem generate : RealGenerationSpec.generateType.{u} := by
  intro companion X _ _ _ t
  refine ⟨total t,?_,?_⟩
  · intro z
    obtain ⟨E,n,rfl⟩ := RealGluing.normal z
    exact (R t).sub_mem (generated companion E) (generated companion (trivial _ n))
  · intro E
    refine ⟨glue (basicLoop false E),glue (basicLoop true E),?_⟩
    intro D G d g
    simp [total,basisEq (b := false) d,basisEq (b := true) g]

end IndexGeometry.TOP05.RealGeneration
