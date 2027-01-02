import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PageProducts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result6_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGrassCW

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs P202.Cellular
universe u
namespace IndexGeometry.TOP05.PageProducts
open Cohomology Couples IncidenceSpec Incidence
set_option maxHeartbeats 2000000

section Algebra
variable {A B C : Couple.{u}} (μ : Pairing A B C)
  (S : Sequence A) (R : Sequence B) (U : Sequence C)

structure Rule : Prop where
  cycles : ∀ (t : ℕ) {p q k n m l : ℤ} (d : k = p+q) (w : l = n+m)
    {x : A.E p n} {y : B.E q m}, Z A t p n x → Z B t q m y → Z C t k l (μ d w x y)
  arrow : ∀ (t : ℕ) {p q k n m l a b c : ℤ} (d : k = p+q) (w : l = n+m)
    (i : a = p+1+t) (j : b = q+1+t) (h : c = k+1+t)
    {x : A.E p n} {y : B.E q m}, Z A t p n x → Z B t q m y →
    ∃ z z', Z A t a (n+1) z ∧ Z B t b (m+1) z' ∧
      Arrow A t p a n x z ∧ Arrow B t q b m y z' ∧
      Arrow C t k c l (μ d w x y)
        (μ (show c = a+q by omega) (show l+1 = n+1+m by omega) z y +
          sign n (μ (show c = p+b by omega) (show l+1 = n+(m+1) by omega) x z'))

structure Ideal (t : ℕ) : Prop where
  left : ∀ {p q k n m l : ℤ} (d : k = p+q) (w : l = n+m)
    {x : A.E p n} {y : B.E q m}, Couples.B A t p n x → Z B t q m y → Couples.B C t k l (μ d w x y)
  right : ∀ {p q k n m l : ℤ} (d : k = p+q) (w : l = n+m)
    {x : A.E p n} {y : B.E q m}, Z A t p n x → Couples.B B t q m y → Couples.B C t k l (μ d w x y)

variable {μ S R U} {t : ℕ}
lemma liftPage {p n : ℤ} (P : Page A t p n) {G : Type u} [AddCommGroup G]
    (f : ∀ x, Z A t p n x → G)
    (sub : ∀ x y hx hy, f (x-y) (Zsub hx hy) = f x hx - f y hy)
    (ker : ∀ x hx, Couples.B A t p n x → f x hx = 0) :
    ∃ g : P.G →+ G, ∀ x hx, g (P.cls x hx) = f x hx := by
  let r := fun a b => ∃ x hx, P.cls x hx = a ∧ f x hx = b
  obtain ⟨g,hg⟩ := descend r (by
    intro a
    obtain ⟨x,hx,rfl⟩ := P.onto a
    exact ⟨_,x,hx,rfl,rfl⟩) (by
    rintro _ _ _ _ ⟨x,hx,rfl,rfl⟩ ⟨y,hy,rfl,rfl⟩
    exact ⟨_,Zsub hx hy,P.minus _ _ _ _,sub _ _ _ _⟩) (by
    rintro _ ⟨x,hx,h,rfl⟩
    exact ker _ _ ((P.zero _ _).mp h))
  exact ⟨g,fun x hx => hg _ _ ⟨x,hx,rfl,rfl⟩⟩

lemma bilinear (r : Rule μ) (I : Ideal μ t) {p q k n m l : ℤ}
    (P : Page A t p n) (Q : Page B t q m) (V : Page C t k l)
    (d : k = p+q) (w : l = n+m) :
    ∃ g : P.G →+ Q.G →+ V.G, ∀ x y hx hy,
      g (P.cls x hx) (Q.cls y hy) = V.cls (μ d w x y) (r.cycles t d w hx hy) := by
  have aux (x) (hx : Z A t p n x) := liftPage Q
    (fun y hy => V.cls _ (r.cycles t d w hx hy)) (by
      intro y z hy hz
      rw [← V.minus,V.eq,map_sub,sub_self]
      exact Bzero) (fun y hy h => (V.zero _ _).mpr (I.right d w hx h))
  choose f hf using aux
  obtain ⟨g,hg⟩ := liftPage P f (by
    intro x z hx hz
    ext a
    obtain ⟨y,hy,rfl⟩ := Q.onto a
    rw [AddMonoidHom.sub_apply,hf,hf,hf,← V.minus,V.eq,map_sub,AddMonoidHom.sub_apply,sub_self]
    exact Bzero) (by
    intro x hx h
    ext a
    obtain ⟨y,hy,rfl⟩ := Q.onto a
    rw [hf,AddMonoidHom.zero_apply,V.zero]
    exact I.left d w h hy)
  exact ⟨g,fun x y hx hy => by rw [hg,hf]⟩

lemma clsSign {p n : ℤ} (P : Page A t p n) (i : ℤ) (x) (hx : Z A t p n x) :
    ∃ h, P.cls (sign i x) h = sign i (P.cls x hx) := by
  unfold sign
  split
  · exact ⟨hx,rfl⟩
  have e := P.minus 0 x Zzero hx
  rw [(P.zero _ _).mpr Bzero] at e
  simpa only [zero_sub] using
    (show ∃ h, P.cls (0-x) h = -P.cls x hx from ⟨_,e.trans (zero_sub _)⟩)

structure AtPage (μ : Pairing A B C) (S : Sequence A) (R : Sequence B) (U : Sequence C)
    (r : Rule μ) (t : ℕ) where
  op : ∀ {p q k n m l : ℤ}, k = p+q → l = n+m →
    (S.page t p n).G →+ (R.page t q m).G →+ (U.page t k l).G
  formula : ∀ {p q k n m l : ℤ} (d : k = p+q) (w : l = n+m) x y hx hy,
    op d w ((S.page t p n).cls x hx) ((R.page t q m).cls y hy) =
      (U.page t k l).cls (μ d w x y) (r.cycles t d w hx hy)

def stage (S : Sequence A) (R : Sequence B) (U : Sequence C) (r : Rule μ) (I : Ideal μ t) :
    AtPage μ S R U r t where
  op d w := (bilinear r I (S.page t _ _) (R.page t _ _) (U.page t _ _) d w).choose
  formula d w := (bilinear r I (S.page t _ _) (R.page t _ _) (U.page t _ _) d w).choose_spec

lemma AtPage.leibniz {r : Rule μ} (P : AtPage μ S R U r t)
    {p q k n m l a b c : ℤ} (d : k = p+q) (w : l = n+m)
    (i : a = p+1+t) (j : b = q+1+t) (h : c = k+1+t) x y :
    U.d t k c l h (P.op d w x y) =
      P.op (show c = a+q by omega) (show l+1 = n+1+m by omega) (S.d t p a n i x) y +
      sign n (P.op (show c = p+b by omega) (show l+1 = n+(m+1) by omega) x (R.d t q b m j y)) := by
  obtain ⟨x,hx,rfl⟩ := (S.page t p n).onto x
  obtain ⟨y,hy,rfl⟩ := (R.page t q m).onto y
  obtain ⟨z,z',hz,hz',e,f,g⟩ := r.arrow t d w i j h hx hy
  rw [S.formula _ _ _ _ i x hx z hz e,R.formula _ _ _ _ j y hy z' hz' f,
    P.formula,P.formula,P.formula]
  obtain ⟨hs,es⟩ := clsSign (U.page t c (l+1)) n _
    (r.cycles t (show c = p+b by omega) (show l+1 = n+(m+1) by omega) hx hz')
  obtain ⟨ha,ea⟩ := (U.page t c (l+1)).plus _ _
    (r.cycles t (show c = a+q by omega) (show l+1 = n+1+m by omega) hz hy) hs
  rw [U.formula _ _ _ _ h _ _ _ ha g,ea,es]

lemma ideals (S : Sequence A) (R : Sequence B) (U : Sequence C) (r : Rule μ)
    (t : ℕ) : Ideal μ t := by
  induction t with
  | zero =>
    constructor
    · intro p q k n m l d w x y hx hy
      rw [((S.initial _ _ _).2.mp hx),map_zero,AddMonoidHom.zero_apply]
      exact Bzero
    · intro p q k n m l d w x y hx hy
      rw [((R.initial _ _ _).2.mp hy),map_zero]
      exact Bzero
  | succ t ih =>
    let P := stage S R U r ih
    constructor
    · intro p q k n m l d w x y hx hy
      obtain ⟨a,rfl⟩ : ∃ a, n = a+1 := ⟨n-1,by omega⟩
      obtain ⟨b,rfl⟩ : ∃ b, l = b+1 := ⟨l-1,by omega⟩
      let i := p-1-t
      let c := k-1-t
      have xz := (S.nested t p _ x).1 ((S.nested (t+1) p _ x).2.2 hx)
      have yz := (R.nested t q m y).1 hy
      obtain ⟨u,hu⟩ := (S.boundaries t i p a (by unfold i; omega) x xz).mpr hx
      have ey := (R.cycles t q (q+1+t) m rfl y yz).mpr hy
      apply (U.boundaries t c k b (by unfold c; omega) _ (r.cycles t d w xz yz)).mp
      refine ⟨P.op (show c = i+q by unfold c i; omega) (show b = a+m by omega)
        u ((R.page t q m).cls y yz),?_⟩
      rw [P.leibniz _ _ (show p = i+1+t by unfold i; omega) rfl,hu,ey,map_zero,
        P.formula]
      simp [sign]
    · intro p q k n m l d w x y hx hy
      obtain ⟨a,rfl⟩ : ∃ a, m = a+1 := ⟨m-1,by omega⟩
      obtain ⟨b,rfl⟩ : ∃ b, l = b+1 := ⟨l-1,by omega⟩
      let i := q-1-t
      let c := k-1-t
      have yz := (R.nested t q _ y).1 ((R.nested (t+1) q _ y).2.2 hy)
      have xz := (S.nested t p n x).1 hx
      obtain ⟨v,hv⟩ := (R.boundaries t i q a (by unfold i; omega) y yz).mpr hy
      have ex := (S.cycles t p (p+1+t) n rfl x xz).mpr hx
      apply (U.boundaries t c k b (by unfold c; omega) _ (r.cycles t d w xz yz)).mp
      let z := P.op (show c = p+i by unfold c i; omega) (show b = n+a by omega)
        ((S.page t p n).cls x xz) v
      refine ⟨sign n z,?_⟩
      have hz := P.leibniz (show c = p+i by unfold c i; omega) (show b = n+a by omega)
        rfl (show q = i+1+t by unfold i; omega) (show k = c+1+t by unfold c; omega)
        ((S.page t p n).cls x xz) v
      rw [ex,hv,map_zero,AddMonoidHom.zero_apply,zero_add,P.formula] at hz
      unfold z sign
      split <;> rename_i hs <;> simp [hz,sign,hs]

lemma descent (S : Sequence A) (R : Sequence B) (U : Sequence C) (r : Rule μ) :
    Nonempty (Descent μ S R U) := by
  let I := ideals S R U r
  let P := fun t => stage S R U r (I t)
  exact ⟨⟨r.cycles,fun t => (I t).left,fun t => (I t).right,
    fun t => (P t).op,fun t => (P t).formula,fun t => (P t).leibniz⟩⟩
end Algebra

open P202.Topology P202.Homology.CellLocalization
variable {X Y W : FinCW.{u}} {T : Theory.{u}}
  {G : Geometry X} {K : Geometry Y} {L : Geometry W}
  {p q k a b c n m l : ℤ} {t : ℕ}

lemma subSk (X : FinCW) (p : ℤ) : Sub X (sk X p) :=
  ⟨skeletalSubcomplex X.X (p+1).toNat,skeletalSubcomplex_carrier _ _⟩

lemma monoSk {i j : ℤ} (h : i ≤ j) : sk X i ⊆ sk X j :=
  skeletonLT_mono (by omega)

def block (X : FinCW) (p b : ℤ) (h : p ≤ b)
    (R : Piece (sk X b) (sk X (p-1))) : Rel X :=
  ⟨_,_,monoSk (by omega),subSk X b,subSk X (p-1),R⟩

abbrev layer (G : Geometry X) (p : ℤ) := block X p p le_rfl (G.L p)

def layers (G : Geometry X) : Layers G :=
  ⟨layer G,fun _ => rfl,fun _ => rfl,fun _ => HEq.rfl⟩

def Inc.refl (A : Rel X) : Inc A A :=
  ⟨Set.Subset.refl _,rfl,.id _,fun _ => rfl⟩

lemma res_id {A : Rel X} (x : H T A n) : res T n (Inc.refl A) x = x :=
  DFunLike.congr_fun (T.identity n A.piece.obj) x

/-- Extend a first-layer representative up to the last skeleton before b.
The very same extension computes a representative of the outgoing arrow. -/
structure Window (G : Geometry X) (T : Theory.{u}) (p b : ℤ) (t : ℕ) where
  R : Piece (sk X (b-1)) (sk X (p-1))
  le : p ≤ b-1
  inc : Inc (layer G p) (block X p (b-1) le R)
  step : Step (block X p (b-1) le R) (layer G b)
  cycle : ∀ n x, Z (coCouple G T).C t p n x ↔
    ∃ y, res T n inc y = x
  obstruction : ∀ n y,
    Z (coCouple G T).C t b (n+1) (delta T n step y) ∧
    Arrow (coCouple G T).C t p b n (res T n inc y) (delta T n step y)

lemma window (G : Geometry X) (T : Theory.{u}) (hb : b = p+1+t) :
    Nonempty (Window G T p b t) := by
  obtain ⟨ε,hε⟩ := coherentSigns.{u}
  obtain ⟨R,v,a,vf,vg,ha,desc⟩ := AHSS.coPairs G ε T (hε _) p b t hb
  have inc : sk X p ⊆ sk X (b-1) := monoSk (by omega)
  have ia (x) : a ((G.L p).atPt x) = R.atPt ⟨x.val,inc x.property⟩ := by
    obtain ⟨y,hy,eq⟩ := ha x
    exact eq.trans (congrArg R.atPt (Subtype.ext hy))
  obtain ⟨c,hc⟩ := quotientPiece (G.Q (p+1)) (G.Q b) (monoSk (by omega))
  have sq : Square (G.co p) v a (.id _) c := by
    constructor
    · refine onPiece (G.L p) (G.co p).f (v.f.comp a) ?_
      intro x
      change _ = v.f (a _)
      rw [G.cf,ia,vf]
    · refine onPiece (G.Q p) (c.comp (G.co p).g) v.g ?_
      intro x
      change c ((G.co p).g _) = _
      rw [G.cg,hc,vg]
  have down (n : ℤ) (y : T.H n R.obj) :
      Down (coCouple G T).C (n+1) (p+1) b
        (boundary T.toGradedFunctor n v.cone v.sus y)
        (Couples.k (coCouple G T).C p n (pull T n (G.L p).obj R.obj a y)) := by
    have h := AHSS.coDown (n := n+1) G T (by omega) c hc
      (boundary T.toGradedFunctor n v.cone v.sus y)
    rw [pullBoundary _ _ _ _ _ sq T n y] at h
    exact h
  refine ⟨⟨R,by omega,⟨inc,rfl,a,ia⟩,
    ⟨rfl,G.Q p,G.Q b,v,vf,vg,(G.co b).f,G.cf b⟩,?_,?_⟩⟩
  · exact fun n => (desc n).1
  · intro n y
    exact ⟨Bj (C := (coCouple G T).C) (p := b) (boundary T.toGradedFunctor n v.cone v.sus y),
      _,down n y,rfl⟩

variable {e : W.X ≃ₜ X.X × Y.X}

lemma fitsBlock (F : Filtered X Y W e) (d : k = p+q)
    (ha : p ≤ a) (hb : q ≤ b) (hc : k ≤ c) (i : c ≤ a+q) (j : c ≤ p+b)
    (A : Piece (sk X a) (sk X (p-1))) (B : Piece (sk Y b) (sk Y (q-1)))
    (C : Piece (sk W c) (sk W (k-1))) :
    Fits e (block X p a ha A) (block Y q b hb B) (block W k c hc C) := by
  constructor
  · intro z hz
    obtain ⟨u,v,h,hu,hv⟩ := (F z (k-1)).mp hz
    by_cases l : u ≤ p-1
    · exact .inl (monoSk l hu)
    exact .inr (monoSk (show v ≤ q-1 by omega) hv)
  · intro z hz hx hy
    obtain ⟨u,v,h,hu,hv⟩ := (F z c).mp hz
    have l : ¬u ≤ p-1 := fun g => hx (monoSk g hu)
    have r : ¬v ≤ q-1 := fun g => hy (monoSk g hv)
    exact ⟨monoSk (show u ≤ a by omega) hu,monoSk (show v ≤ b by omega) hv⟩

lemma fitsLayer (F : Filtered X Y W e) (G : Geometry X) (K : Geometry Y)
    (L : Geometry W) (d : k = p+q) : Fits e (layer G p) (layer K q) (layer L k) :=
  fitsBlock F d le_rfl le_rfl le_rfl (by omega) (by omega) _ _ _

def pairing (E : External T) (F : Filtered X Y W e) (G : Geometry X) (K : Geometry Y)
    (L : Geometry W) :
    Pairing (coCouple G T).C (coCouple K T).C (coCouple L T).C :=
  fun d w => E.mul (fitsLayer F G K L d) w

section Faces
open Set
lemma closedSk (X : FinCW) (a : ℤ) : IsClosed (sk X a) := by
  obtain ⟨D,e⟩ := subSk X a
  rw [← e]
  exact subcomplexClosed D

lemma cellSupported (L : Geometry W) {s : ℕ} (i : Cell W.X s) {P : W.X → Prop}
    (h : ∀ w ∈ openCell W.X s i, P w) :
    Supported (layer L s) (D := sph s) (cellIn L i) P := by
  intro z
  obtain ⟨v,rfl⟩ := (diskPlusQuot s).surjective z
  rcases v with _|x
  · exact .inl (cellIn L i).point_eq
  change cellIn L i (IncidenceIntegral.diskSphere s x) = _ ∨
    ∃ w : sk W s, cellIn L i (IncidenceIntegral.diskSphere s x) = (L.L s).atPt w ∧ P w.val
  rcases lt_or_eq_of_le (Metric.mem_closedBall.mp x.property) with l|l
  · exact .inr ⟨diskAt W s i x,wedgeDisk W s L i x,
      h _ ⟨⟨_,Metric.mem_ball.mpr l⟩,rfl⟩⟩
  · rw [(diskBoundary x).mpr (Metric.mem_sphere.mpr l)]
    exact .inl (cellIn L i).point_eq

/-- A closed cover disjoint off the preceding skeleton assigns each open
cell to one side. The cell inclusions jointly detect cohomology. -/
lemma faceExt (T : Theory.{u}) (L : Geometry W) (c n : ℤ) (P Q : Set W.X)
    (hp : IsClosed P) (hq : IsClosed Q) (cover : sk W c ⊆ P ∪ Q)
    (meet : P ∩ Q ⊆ sk W (c-1)) (x y : H T (layer L c) n)
    (h : ∀ (D : CW.{u}) (f : BasedMap D.val (layer L c).piece.obj.val),
      (Supported (layer L c) (D := D) f P ∨ Supported (layer L c) (D := D) f Q) →
      probe T n (layer L c) (D := D) f x = probe T n (layer L c) (D := D) f y) :
    x = y := by
  cases c with
  | negSucc k => exact (T.reduced n _ (negLayer L _ (by omega))).elim x y
  | ofNat s =>
    let a := coShift T (n-s) s n (by omega)
    apply (coLayer W s L T n (n-s) a).injective
    apply coExt (B := W) (s := s)
    intro i
    refine (coEval L T a x i).trans (Eq.trans ?_ (coEval L T a y i).symm)
    apply congrArg a.symm
    apply h (sph s) (cellIn L i)
    have pc : IsPreconnected (openCell W.X s i) := by
      let : PreconnectedSpace (OpenDisk s) :=
        isPreconnected_iff_preconnectedSpace.mp (convex_ball _ _).isPreconnected
      exact isPreconnected_range (CWStructure.interior_embedding s i).continuous
    have cov : openCell W.X s i ⊆ P ∪ Q := by
      intro z hz
      apply cover
      exact mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨show s < ((s : ℤ)+1).toNat by omega,mem_iUnion.mpr ⟨i,hz⟩⟩⟩
    by_cases l : openCell W.X s i ⊆ P
    · exact .inl (cellSupported L i (fun _ w => l w))
    obtain ⟨z,hz,hp'⟩ := Set.not_subset.mp l
    right
    apply cellSupported L i
    intro w hw
    apply (cov hw).resolve_left
    intro g
    obtain ⟨v,hv,hm⟩ := isPreconnected_closed_iff.mp pc P Q hp hq cov
      ⟨w,hw,g⟩ ⟨z,hz,(cov hz).resolve_left hp'⟩
    exact disjoint_left.mp (openCellDisjointSkeletonLT s i) hv ((below W s).le (meet hm))

lemma Supported.imp {C : Rel W} {D : CW.{u}} {f : BasedMap D.val C.piece.obj.val}
    {P Q : W.X → Prop} (h : Supported C (D := D) f P)
    (w : ∀ z, P z → Q z) : Supported C (D := D) f Q := by
  intro z
  rcases h z with l|⟨x,hx,g⟩
  · exact .inl l
  exact .inr ⟨x,hx,w _ g⟩

lemma mapSign {V U : Type u} [AddCommGroup V] [AddCommGroup U] (f : V →+ U) (x : V) :
    f (sign n x) = sign n (f x) := by unfold sign; split <;> simp

lemma faces (E : External T) (F : Filtered X Y W e) (L : Geometry W)
    {A A' : Rel X} {B B' : Rel Y} {C : Rel W}
    (α : Step A A') (β : Step B B') (γ : Step C (layer L c))
    (hi : A.hi = sk X (a-1)) (hj : B.hi = sk Y (b-1))
    (hc : c = a+q) (hb : q ≤ b-1)
    (h : Fits e A B C) (i : Fits e A' B (layer L c)) (j : Fits e A B' (layer L c))
    (d : l = n+m) (x : H T A n) (y : H T B m) :
    delta T l γ (E.mul h d x y) =
      E.mul i (show l+1 = n+1+m by omega) (delta T n α x) y +
      sign n (E.mul j (show l+1 = n+(m+1) by omega) x (delta T m β y)) := by
  let P := {z | (e z).1 ∈ sk X (a-1)}
  let Q := {z | (e z).2 ∈ sk Y q}
  have cov : sk W c ⊆ P ∪ Q := by
    intro z hz
    obtain ⟨u,v,g,hu,hv⟩ := (F z c).mp hz
    by_cases w : u ≤ a-1
    · exact .inl (monoSk w hu)
    exact .inr (monoSk (show v ≤ q by omega) hv)
  have meet : P ∩ Q ⊆ sk W (c-1) :=
    fun z hz => (F z _).mpr ⟨a-1,q,by omega,hz.1,hz.2⟩
  refine faceExt T L c (l+1) P Q ((closedSk X _).preimage e.continuous.fst)
    ((closedSk Y _).preimage e.continuous.snd) cov meet _ _ ?_
  intro D f hf
  rw [map_add,mapSign]
  rcases hf with first|second
  · have g := first.imp (Q := fun z => (e z).1 ∈ A.hi) (fun _ u => hi.ge u)
    have z := E.vanish i (show l+1 = n+1+m by omega) (delta T n α x) y (D := D) f
      (g.imp fun _ u => .inl (α.seam.le u))
    rw [z,zero_add]
    exact E.second β γ h j d x y (D := D) f g
  · have g := second.imp (Q := fun z => (e z).2 ∈ B.hi) (fun _ u => hj.ge (monoSk hb u))
    have z := E.vanish j (show l+1 = n+(m+1) by omega) x (delta T m β y) (D := D) f
      (g.imp fun _ u => .inr (β.seam.le u))
    rw [z,E.first α γ h i d x y (D := D) f g]
    simp [sign]
end Faces

lemma transfer (E : External T) (F : Filtered X Y W e)
    (d : k = p+q) (w : l = n+m)
    (i : a = p+1+t) (j : b = q+1+t) (h : c = k+1+t)
    {x : (coCouple G T).C.E p n} {y : (coCouple K T).C.E q m}
    (hx : Z (coCouple G T).C t p n x) (hy : Z (coCouple K T).C t q m y)
    (L : Geometry W) :
    Z (coCouple L T).C t k l (pairing E F G K L d w x y) ∧
    ∃ z z', Z (coCouple G T).C t a (n+1) z ∧ Z (coCouple K T).C t b (m+1) z' ∧
      Arrow (coCouple G T).C t p a n x z ∧ Arrow (coCouple K T).C t q b m y z' ∧
      Arrow (coCouple L T).C t k c l (pairing E F G K L d w x y)
        (pairing E F G K L (show c = a+q by omega) (show l+1 = n+1+m by omega) z y +
          sign n (pairing E F G K L (show c = p+b by omega) (show l+1 = n+(m+1) by omega) x z')) := by
  obtain ⟨A⟩ := window G T i
  obtain ⟨B⟩ := window K T j
  obtain ⟨C⟩ := window L T h
  obtain ⟨u,rfl⟩ := (A.cycle n x).mp hx
  obtain ⟨v,rfl⟩ := (B.cycle m y).mp hy
  have long := fitsBlock F d A.le B.le C.le (by omega) (by omega) A.R B.R C.R
  have left := fitsBlock F (show c = a+q by omega) le_rfl B.le le_rfl
    (by omega) (by omega) (G.L a) B.R (L.L c)
  have right := fitsBlock F (show c = p+b by omega) A.le le_rfl le_rfl
    (by omega) (by omega) A.R (K.L b) (L.L c)
  have eq := E.restrict A.inc B.inc C.inc (fitsLayer F G K L d) long w u v
  refine ⟨(C.cycle _ _).mpr ⟨_,eq⟩,_,_,(A.obstruction n u).1,(B.obstruction m v).1,
    (A.obstruction n u).2,(B.obstruction m v).2,?_⟩
  have o := (C.obstruction l (E.mul long w u v)).2
  have el := E.restrict (Inc.refl (layer G a)) B.inc (Inc.refl (layer L c))
    (fitsLayer F G K L (show c = a+q by omega)) left
    (show l+1 = n+1+m by omega) (delta T n A.step u) v
  have er := E.restrict A.inc (Inc.refl (layer K b)) (Inc.refl (layer L c))
    (fitsLayer F G K L (show c = p+b by omega)) right
    (show l+1 = n+(m+1) by omega) u (delta T m B.step v)
  rw [res_id,res_id] at el er
  rw [eq,faces E F L A.step B.step C.step (a := a) (b := b) (q := q) rfl rfl (by omega) (by omega) long left right w u v,el,er] at o
  exact o

lemma rule (E : External T) (F : Filtered X Y W e) (G : Geometry X) (K : Geometry Y)
    (L : Geometry W) : Rule (pairing E F G K L) where
  cycles t _ _ _ _ _ _ d w _ _ hx hy :=
    (transfer E F d w (t := t) rfl rfl rfl hx hy L).1
  arrow _ _ _ _ _ _ _ _ _ _ d w i j h _ _ hx hy :=
    (transfer E F d w i j h hx hy L).2

namespace ProductCW
open Set Topology
open JointTopology.Bundles.Grass.Schubert (disk_product)

abbrev Label (X : FinCW) := Σ i, Cell X.X i
abbrev Rect (X Y : FinCW) (r : ℕ) :=
  {z : Label X × Label Y // r = z.1.1 + z.2.1}

def disk {r i j : ℕ} (h : r = i+j) := (disk_product h).choose

lemma disk_open {r i j : ℕ} (h : r = i+j) (x : Disk i) (y : Disk j) :
    (disk h (x,y)).val ∈ OpenDisk r ↔ x.val ∈ OpenDisk i ∧ y.val ∈ OpenDisk j := by
  simpa only [disk,OpenDisk,Metric.mem_ball,dist_zero_right] using (disk_product h).choose_spec x y

lemma split_open {r i j : ℕ} (h : r = i+j) (z : OpenDisk r) :
    ((disk h).symm (interiorInclusion r z)).1.val ∈ OpenDisk i ∧
    ((disk h).symm (interiorInclusion r z)).2.val ∈ OpenDisk j := by
  apply (disk_open h _ _).mp
  rw [Prod.mk.eta,Homeomorph.apply_symm_apply]
  exact z.property

def split {r i j : ℕ} (h : r = i+j) (z : OpenDisk r) : ↥(OpenDisk i) × ↥(OpenDisk j) :=
  (⟨_,(split_open h z).1⟩,⟨_,(split_open h z).2⟩)

lemma split_surj {r i j : ℕ} (h : r = i+j) : Function.Surjective (split h) := by
  rintro ⟨x,y⟩
  let w := (interiorInclusion i x,interiorInclusion j y)
  let z : OpenDisk r := ⟨(disk h w).val,(disk_open h _ _).mpr ⟨x.property,y.property⟩⟩
  have eq : (disk h).symm (interiorInclusion r z) = w := (disk h).symm_apply_apply w
  refine ⟨z,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · exact congrArg (fun a => a.1.val) eq
  · exact congrArg (fun a => a.2.val) eq

lemma interior_emb (r : ℕ) : IsEmbedding (interiorInclusion r) :=
  IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
    IsEmbedding.subtypeVal

lemma split_emb {r i j : ℕ} (h : r = i+j) : IsEmbedding (split h) := by
  have hc := (disk h).symm.continuous.comp (interior_emb r).continuous
  exact IsEmbedding.of_comp
    (((continuous_subtype_val.comp hc.fst).subtype_mk _).prodMk
      ((continuous_subtype_val.comp hc.snd).subtype_mk _))
    ((interior_emb i).prodMap (interior_emb j)).continuous
    ((disk h).symm.isEmbedding.comp (interior_emb r))

@[instance_reducible] def cells (X Y : FinCW.{u}) : CellStructure (X.X × Y.X) where
  Cell := Rect X Y
  characteristic _r z :=
    ((characteristic X.X _ z.val.1.2).prodMap (characteristic Y.X _ z.val.2.2)).comp
      ⟨(disk z.property).symm,(disk z.property).symm.continuous⟩

section
variable (X Y : FinCW.{u})
local instance : CellStructure (X.X × Y.X) := cells X Y

lemma emb (r : ℕ) (z : Rect X Y r) : IsEmbedding (interiorMap (X.X × Y.X) r z) :=
  ((CWStructure.interior_embedding _ z.val.1.2).prodMap
    (CWStructure.interior_embedding _ z.val.2.2)).comp (split_emb z.property)

lemma rectangle (r : ℕ) (z : Rect X Y r) :
    openCell (X.X × Y.X) r z =
      openCell X.X _ z.val.1.2 ×ˢ openCell Y.X _ z.val.2.2 := by
  let f := interiorMap X.X _ z.val.1.2
  let g := interiorMap Y.X _ z.val.2.2
  change range (Prod.map f g ∘ split z.property) = range f ×ˢ range g
  rw [Function.Surjective.range_comp (split_surj _)]
  ext ⟨x,y⟩
  constructor
  · rintro ⟨⟨u,v⟩,he⟩
    exact ⟨⟨u,congrArg Prod.fst he⟩,⟨v,congrArg Prod.snd he⟩⟩
  · rintro ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩
    exact ⟨(u,v),rfl⟩

lemma stages (z : X.X × Y.X) (r : ℤ) :
    z ∈ skeletonLT (X.X × Y.X) (r+1).toNat ↔
      ∃ i j : ℤ, i+j ≤ r ∧ z.1 ∈ sk X i ∧ z.2 ∈ sk Y j := by
  simp only [sk,skeletonLT,mem_iUnion]
  constructor
  · rintro ⟨n,hn,c,hc⟩
    change Rect X Y n at c
    rw [rectangle] at hc
    have e := c.property
    exact ⟨c.val.1.1,c.val.2.1,by omega,⟨c.val.1.1,by omega,c.val.1.2,hc.1⟩,
      ⟨c.val.2.1,by omega,c.val.2.2,hc.2⟩⟩
  · rintro ⟨i,j,h,⟨a,ha,x,hx⟩,⟨b,hb,y,hy⟩⟩
    let c : Rect X Y (a+b) := ⟨(⟨a,x⟩,⟨b,y⟩),rfl⟩
    refine ⟨a+b,by omega,c,?_⟩
    rw [rectangle]
    exact ⟨hx,hy⟩

def forget (z : Σ n, Rect X Y n) := z.2.val

lemma injective : Function.Injective (forget X Y) := by
  rintro ⟨_,⟨z,rfl⟩⟩ ⟨_,⟨w,rfl⟩⟩ (h : z = w)
  subst w
  rfl

lemma finite : Finite (Σ n, Rect X Y n) := by
  let : Finite (Label X) := X.fin
  let : Finite (Label Y) := Y.fin
  exact Finite.of_injective _ (injective X Y)

lemma uniqueCell {V : FinCW} {x : V.X} {a b : Label V}
    (h : x ∈ openCell V.X _ a.2) (g : x ∈ openCell V.X _ b.2) : a = b :=
  Classical.byContradiction fun e => disjoint_left.mp
    (CWStructure.disjoint_interiors (mem_univ a) (mem_univ b) e) h g

lemma separate : (univ : Set (Σ n, Cell (X.X × Y.X) n)).PairwiseDisjoint
    (fun c => openCell (X.X × Y.X) c.1 c.2) := by
  rintro ⟨n,a⟩ _ ⟨m,b⟩ _ h
  apply disjoint_left.mpr
  intro z hz gz
  change z ∈ openCell (X.X × Y.X) n a at hz
  change z ∈ openCell (X.X × Y.X) m b at gz
  change Rect X Y n at a
  change Rect X Y m at b
  rw [rectangle X Y n a] at hz
  rw [rectangle X Y m b] at gz
  exact h (injective X Y (Prod.ext (uniqueCell hz.1 gz.1) (uniqueCell hz.2 gz.2)))

lemma cover : (⋃ n, ⋃ c : Cell (X.X × Y.X) n, openCell (X.X × Y.X) n c) = univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨i,x,hx⟩ := mem_iUnion₂.mp ((CWStructure.cover (X := X.X)).ge (mem_univ z.1))
  obtain ⟨j,y,hy⟩ := mem_iUnion₂.mp ((CWStructure.cover (X := Y.X)).ge (mem_univ z.2))
  let c : Rect X Y (i+j) := ⟨(⟨i,x⟩,⟨j,y⟩),rfl⟩
  refine mem_iUnion₂.mpr ⟨_,c,?_⟩
  rw [rectangle]
  exact ⟨hx,hy⟩

lemma diskLevel {V : FinCW} {r : ℕ} (x : Cell V.X r) (w : Disk r) :
    characteristic V.X r x w ∈ sk V r := by
  unfold sk
  rw [show ((r : ℤ)+1).toNat = r+1 by omega]
  exact (diskToSkeleton V.X CWStructure.boundary_lands r x w).property

lemma rimLevel {V : FinCW} {r : ℕ} (x : Cell V.X r) (w : Disk r)
    (h : w.val ∉ OpenDisk r) : characteristic V.X r x w ∈ sk V (r-1) := by
  have a := w.property
  simp only [Disk,OpenDisk,Metric.mem_closedBall,Metric.mem_ball,dist_zero_right,not_lt] at a h
  have l : w.val ∈ Sphere r := by
    simpa only [Sphere,Metric.mem_sphere,dist_zero_right] using le_antisymm a h
  unfold sk
  rw [show ((r : ℤ)-1+1).toNat = r by omega]
  exact CWStructure.boundary_lands r x (mem_univ ⟨_,l⟩)

lemma rim (r : ℕ) (z : Rect X Y r) :
    MapsTo (boundaryMap (X.X × Y.X) r z) univ (skeletonLT (X.X × Y.X) r) := by
  intro w _
  let x := (disk z.property).symm (boundaryInclusion r w)
  have outside : x.1.val ∉ OpenDisk _ ∨ x.2.val ∉ OpenDisk _ := by
    by_contra! h
    have a := (disk_open z.property x.1 x.2).mpr h
    rw [Prod.mk.eta,show disk z.property x = boundaryInclusion r w from
      (disk z.property).apply_symm_apply _] at a
    exact (ne_of_lt (Metric.mem_ball.mp a)) (Metric.mem_sphere.mp w.property)
  have eq := z.property
  apply (show skeletonLT (X.X × Y.X) ((r : ℤ)-1+1).toNat ⊆ skeletonLT (X.X × Y.X) r
    from skeletonLT_mono (by omega))
  apply (stages X Y _ ((r : ℤ)-1)).mpr
  rcases outside with h|h
  · exact ⟨_,_,by omega,rimLevel (V := X) z.val.1.2 x.1 h,diskLevel (V := Y) z.val.2.2 x.2⟩
  · exact ⟨_,_,by omega,diskLevel (V := X) z.val.1.2 x.1,rimLevel (V := Y) z.val.2.2 x.2 h⟩

lemma existsCW : ∃ D : CWStructure (X.X × Y.X), D.toCellStructure = cells X Y := by
  classical
  let : Finite (Σ n, Cell (X.X × Y.X) n) := finite X Y
  refine weakCWConstructor (emb X Y) (separate X Y) (cover X Y) (rim X Y) ?_ ?_
  · intro n c
    refine ⟨Set.finite_univ.toFinset,?_⟩
    intro z _
    obtain ⟨i,x,hx⟩ := mem_iUnion₂.mp ((cover X Y).ge (mem_univ z))
    exact mem_iUnion₂.mpr ⟨⟨i,x⟩,by simp,hx⟩
  · intro A
    refine ⟨fun h n c => h.preimage (characteristic _ n c).continuous,fun h => ?_⟩
    let f := fun z : Σ n, Cell (X.X × Y.X) n => characteristic (X.X × Y.X) z.1 z.2
    have e : A = ⋃ z, f z '' (f z ⁻¹' A) := by
      ext w
      constructor
      · intro hw
        obtain ⟨i,x,⟨v,rfl⟩⟩ := mem_iUnion₂.mp ((cover X Y).ge (mem_univ w))
        exact mem_iUnion.mpr ⟨⟨i,x⟩,interiorInclusion i v,hw,rfl⟩
      · intro hw
        obtain ⟨z,y,hy,rfl⟩ := mem_iUnion.mp hw
        exact hy
    rw [e]
    exact isClosed_iUnion_of_finite fun z =>
      ((h _ _).isCompact.image (f z).continuous).isClosed

lemma model : ∃ (W : FinCW.{u}) (e : W.X ≃ₜ X.X × Y.X), Filtered X Y W e := by
  obtain ⟨@⟨S,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩,hs⟩ := existsCW X Y
  change S = cells X Y at hs
  subst S
  let D : CWStructure (X.X × Y.X) := @CWStructure.mk _ _ (cells X Y) h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  exact ⟨{ X := X.X × Y.X, top := inferInstance, cw := D, fin := finite X Y },Homeomorph.refl _,stages X Y⟩
end
end ProductCW

theorem pageProducts : products.{u} := by
  refine ⟨ProductCW.model,?_⟩
  intro T E
  obtain ⟨ε,hε⟩ := coherentSigns.{u}
  refine ⟨pointObj,geometry,fun X => layers (geometry X),
    fun X => coPage (geometry X) ε T (hε _),?_,?_,?_⟩
  · intro X
    exact ⟨(prove_construction _).2.2,AHSS.coSecond _,AHSS.coLimit _ ε T (hε _),
      AHSS.coPairs _ ε T (hε _)⟩
  · intro X Y f
    obtain ⟨m⟩ := induced (geometry X) (geometry Y) f
    exact ⟨m,coNatural _ _ ε T m (hε _) (hε _)⟩
  · intro X Y W e F
    refine ⟨pairing E F (geometry X) (geometry Y) (geometry W),?_,?_⟩
    · intro p q k n m l d w x y
      exact ⟨fitsLayer F _ _ _ d,x,y,HEq.rfl,HEq.rfl,HEq.rfl⟩
    · intro S R U
      exact descent S R U (rule E F _ _ _)

end IndexGeometry.TOP05.PageProducts
