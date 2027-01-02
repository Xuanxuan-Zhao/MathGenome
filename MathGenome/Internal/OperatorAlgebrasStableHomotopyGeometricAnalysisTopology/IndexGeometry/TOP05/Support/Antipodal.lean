import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Antipodal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_A2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_A3
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealGluingFixed

noncomputable section
namespace IndexGeometry.TOP05.Antipodal
open AntipodalSpec RealSpec RealGluingSpec RealGluing RealGluing.Sequence
open JointGeometry.Spectra.Specs
universe u
set_option maxHeartbeats 800000

open ClassicalGroups in
theorem torsion : torsionType := by
  intro b x hx
  obtain ⟨L,_,mul,hom,_,stable⟩ := (clutching 3 b).1
  obtain ⟨sur,inj⟩ := stable 5 le_rfl
  obtain ⟨g,rfl⟩ := sur x
  obtain ⟨h,hh⟩ := sur 0
  obtain ⟨w,_,add,detect⟩ := LowOrthogonal.result.2.2.1 5 le_rfl b
  have a := (detect (ClassicalGroups.product g g) h).mpr (inj _ _ (by rw [mul,hx,hh]))
  have c := (detect (ClassicalGroups.product h h) h).mpr (inj _ _ (by rw [mul,hh,add_zero]))
  rw [add] at a c
  exact (hom 5 g h ((detect g h).mp (by omega))).trans hh

variable {P Q R : RealSpec.Pointed.{u}} {T : RealSpec.Pointed.{0}}
def axes (P : RealSpec.Pointed.{u}) (T : RealSpec.Pointed.{0}) : Set (P.base × T.base) :=
  {p | p.1 = P.base.point ∨ p.2 = T.base.point}

lemma goodSmash (hp : Good P) (ht : Good T) : Good (smashSpace P T) := by
  obtain ⟨cp,tp⟩ := hp
  obtain ⟨ct,tt⟩ := ht
  have closed : IsClosed (axes P T) :=
    (isClosed_singleton.preimage continuous_fst).union
      (isClosed_singleton.preimage continuous_snd)
  exact ⟨inferInstanceAs (CompactSpace (Quot (collapseRel (· ∈ axes P T)))),
    Gluing.hausdorffQuot (A := axes P T) closed⟩

lemma splitPt {x y : P.base} {z w : T.base} (e : pt P T x z = pt P T y w) :
    (x = y ∧ z = w) ∨ (x = P.base.point ∨ z = T.base.point) ∧
      (y = P.base.point ∨ w = T.base.point) :=
  (quot_sep (A := axes P T) (x := (x,z)) (y := (y,w)) e).imp_left Prod.mk.inj

lemma atPt (P : RealSpec.Pointed.{u}) (T : RealSpec.Pointed.{0}) (x : P.base) (z : T.base) :
    pt P T x z = (smashSpace P T).base.point ↔ x = P.base.point ∨ z = T.base.point := by
  constructor
  · intro h
    exact (splitPt (P := P) (T := T) (x := x) (z := z)
      (y := P.base.point) (w := T.base.point) h).elim (fun e => Or.inl e.1) And.left
  · intro h
    exact Quot.sound (r := collapseRel (· ∈ axes P T)) (a := (x,z))
      (b := (P.base.point,T.base.point)) ⟨h,Or.inl rfl⟩

lemma extendCofiber {i : Arrow P Q} {p : Arrow Q R} (h : Cofiber i p) (T : RealSpec.Pointed.{0}) :
    Cofiber (extend T i) (extend T p) := by
  have base (x : P.base) (z : T.base) (e : i.f x = Q.base.point ∨ z = T.base.point) :
      pt P T x z = (smashSpace P T).base.point :=
    (atPt _ _ _ _).2 (e.imp_left (fun he => h.inj (he.trans i.pt.symm)))
  constructor
  · rintro ⟨x,z⟩ ⟨y,w⟩ e
    change pt Q T (i.f x) z = pt Q T (i.f y) w at e
    rcases splitPt e with ⟨a,rfl⟩|⟨a,b⟩
    · exact congrArg (fun u => pt P T u z) (h.inj a)
    · exact (base _ _ a).trans (base _ _ b).symm
  · rintro ⟨y,z⟩
    obtain ⟨x,rfl⟩ := h.onto y
    exact ⟨pt Q T x z,rfl⟩
  · intro y₀
    constructor
    · revert y₀
      rintro ⟨y,z⟩ e
      change pt R T (p.f y) z = (smashSpace R T).base.point at e
      rcases (atPt _ _ _ _).1 e with a|a
      · obtain ⟨x,rfl⟩ := (h.fiber y).1 a
        exact ⟨pt P T x z,rfl⟩
      · exact ⟨_,(extend T i).pt.trans ((atPt Q T y z).2 (Or.inr a)).symm⟩
    · rintro ⟨⟨x,z⟩,rfl⟩
      exact (atPt R T (p.f (i.f x)) z).2 (Or.inl ((h.fiber _).2 ⟨x,rfl⟩))
  · rintro ⟨x,z⟩ ⟨y,w⟩ e
    change pt R T (p.f x) z = pt R T (p.f y) w at e
    rcases splitPt e with ⟨a,rfl⟩|⟨a,_⟩
    · exact (h.sep x y a).imp (congrArg (fun u => pt Q T u z))
        (fun b => (atPt R T _ z).2 (Or.inl b))
    · exact Or.inr ((atPt R T _ z).2 a)

lemma repGood (ht : Good T) (n : ℕ) (hp : Good P) : Good (rep T n P) := by
  induction n generalizing P with
  | zero => exact hp
  | succ n ih => exact ih (goodSmash hp ht)

lemma lineGood (t : Action ℝ) : Good (RealSpec.sphere t) :=
  ⟨inferInstanceAs (CompactSpace (OnePoint ℝ)),inferInstanceAs (T2Space (OnePoint ℝ))⟩

lemma suspendedGood (q : ℤ) (hp : Good P) : Good (suspended q P) :=
  repGood (lineGood _) _ hp

lemma repCofiber (T : RealSpec.Pointed.{0}) (n : ℕ) {i : Arrow P Q} {p : Arrow Q R}
    (h : Cofiber i p) : Cofiber (lifts T n i) (lifts T n p) := by
  induction n generalizing P Q R with
  | zero => exact h
  | succ n ih => exact ih (extendCofiber h T)

def Natural (q : ℤ) (e : Transport.{u} q) : Prop :=
  ∀ {X Y : RealSpec.Pointed.{u}} (hx : Good X) (hy : Good Y) (i : Arrow X Y),
    ∃ r s, Induces (shift q i) r ∧ Induces (extend F (shift (q+1) i)) s ∧
      ∀ z, e X hx (r z) = s (e Y hy z)

theorem exact_of_natural {q : ℤ} {e : Transport.{u} q} (h : Natural q e) :
    ExactTransport q e := by
  refine ⟨h,?_⟩
  intro X Y Z hx hy hz i p hc
  obtain ⟨a,s,ha,hs,comm⟩ := h hx hy i
  obtain ⟨cx,tx⟩ := suspendedGood (q+1) hx
  obtain ⟨cy,ty⟩ := suspendedGood (q+1) hy
  obtain ⟨cz,tz⟩ := suspendedGood (q+1) hz
  obtain ⟨f,hf⟩ := induces (shift (q+1) p)
  obtain ⟨r,hr⟩ := induces (shift (q+1) i)
  have hc' : Cofiber (shift (q+1) i) (shift (q+1) p) :=
    repCofiber _ _ ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2⟩
  obtain ⟨d,hd⟩ := hc'.boundary loop
  refine ⟨a,f,r,loop,d,ha,hf,hr,⟨cut _ loop,hd⟩,?_,?_,hc'.absolute hr hf⟩
  · intro x
    change d (e X hx x) = 0 ↔ _
    have hl : Induces (Sequence.lift (shift (q+1) i)) s := by
      obtain ⟨l,hl,hs'⟩ := hs
      exact ⟨l,hl,hs'⟩
    rw [hd,hc'.range hl]
    constructor
    · rintro ⟨y,hy'⟩
      obtain ⟨z,rfl⟩ := (e Y hy).surjective y
      exact ⟨z,(e X hx).injective ((comm z).trans hy')⟩
    · rintro ⟨z,rfl⟩
      exact ⟨_,(comm z).symm⟩
  · intro z
    rw [hc'.relative loop hf]
    constructor
    · rintro ⟨x,hh⟩
      obtain ⟨y,rfl⟩ := (e X hx).surjective x
      exact ⟨y,(hd _ _).mpr hh⟩
    · rintro ⟨x,hh⟩
      exact ⟨_,(hd (e X hx x) z).mp hh⟩

lemma fixedStep (n : ℕ) :
    ∃ e : ∀ X : RealSpec.Pointed.{u}, reduced (rep F (n+1) X) ≃+ reduced (susp (rep F n X)),
      ∀ {X Y : RealSpec.Pointed.{u}}, Good Y → ∀ i : Arrow X Y,
        ∃ r s, Induces (lifts F (n+1) i) r ∧ Induces (extend F (lifts F n i)) s ∧
          ∀ z, e X (r z) = s (e Y z) := by
  induction n with
  | zero =>
    refine ⟨fun _ => AddEquiv.refl _,?_⟩
    intro X Y hy i
    obtain ⟨c,t⟩ := goodSmash hy (lineGood fixedLine)
    obtain ⟨r,hr⟩ := induces (extend F i)
    exact ⟨r,r,hr,hr,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨e,he⟩ := ih
    exact ⟨fun X => e (susp X),fun hy i => he (goodSmash hy (lineGood fixedLine)) (extend F i)⟩

def Compare (T U : RealSpec.Pointed.{0}) (n m : ℕ) : Prop :=
  ∃ e : ∀ X : RealSpec.Pointed.{u}, Good X → reduced (rep T n X) ≃+ reduced (susp (rep U m X)),
    ∀ {X Y : RealSpec.Pointed.{u}} (hx : Good X) (hy : Good Y) (i : Arrow X Y),
      ∃ r s, Induces (lifts T n i) r ∧ Induces (extend F (lifts U m i)) s ∧
        ∀ z, e X hx (r z) = s (e Y hy z)

abbrev dir (q : ℤ) := RealSpec.sphere (if q ≤ 0 then fixedLine else reversedLine)

lemma compare_exact (q : ℤ) (h : Compare.{u} (dir q) (dir (q+1)) q.natAbs (q+1).natAbs) :
    ∃ e : Transport.{u} q, ExactTransport q e := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,exact_of_natural (e := e) (q := q) he⟩

theorem negative (n : ℕ) : ∃ e : Transport.{u} (Int.negSucc n),
    ExactTransport (Int.negSucc n) e := by
  apply compare_exact
  unfold dir
  rw [ite_eq_left (by omega),ite_eq_left (by omega),show (Int.negSucc n).natAbs = n+1 by omega,
    show (Int.negSucc n + 1).natAbs = n by omega]
  obtain ⟨e,he⟩ := fixedStep.{u} n
  exact ⟨fun X _ => e X,fun _ hy i => he hy i⟩

open RealPencil RealPencilSpec BalancedSpec
open scoped TensorProduct

lemma tensor_eq {X : Type u} [TopologicalSpace X] {t : RealSpec.Action X}
    {E : RealBundle t} {L : RealBundle balancedSphere.action} {D : RealBundle (prod t)}
    (ht : Tensor E L D) : ofBundle _ (exteriorBundle E L) = ofBundle _ D := by
  obtain ⟨e,hr,hc⟩ := ht
  apply of_iso
  refine isoOfBijective ⟨fun p => (e p.1 p.2).toLinearMap,?_,?_⟩
    (fun p => (e p.1 p.2).bijective)
  · intro p v
    change E.F p.1 ⊗[ℂ] L.F p.2 at v
    change e _ _ (TensorProduct.map (E.lift p.1) (L.lift p.2) v) = D.lift p (e _ _ v)
    induction v using TensorProduct.inductionOn with
    | add _ _ a b => rw [map_add,map_add,map_add,map_add,a,b]
    | tmul a b => exact (hr _ _ a b).symm
  · intro i j v
    change E.F i.1 ⊗[ℂ] L.F i.2 at v
    induction v using TensorProduct.inductionOn with
    | add a b ha hb =>
      apply (ha.add hb).congr
      intro p _
      exact map_add ((D.get j p).comp ((e p.1 p.2).toLinearMap.comp
        ((exteriorBundle E L).put i p))) a b
    | tmul a b => exact hc i.1 i.2 j a b

lemma canonical (P : RealSpec.Pointed.{u}) (hp : Good P) :
    ∃ e : reduced P ≃+ reduced (smash P),
      ∀ z, pullKR (collapseSphere P) (e z).val = exterior P.action z.val b.val := by
  obtain ⟨cp,tp⟩ := hp
  obtain ⟨q,m,hq,hm,_,e,he⟩ := Balanced.pointed P
  have qm : q = pullKR (collapseSphere P) := by
    apply AddMonoidHom.ext
    apply onGenerators
    exact hq
  have mm : m = exterior P.action := by
    apply AddMonoidHom.ext
    apply onGenerators
    intro E
    apply AddMonoidHom.ext
    apply onGenerators
    intro L
    obtain ⟨D,hD,hv⟩ := hm E L
    rw [hv,exterior_of,tensor_eq hD]
  subst q m
  exact ⟨e,he⟩

def along (i : Arrow P Q) : Map (prod P.action) (prod Q.action) :=
  ⟨⟨Prod.map i.f id,i.f.continuous.prodMap continuous_id⟩,fun p => Prod.ext (i.eqv p.1) rfl⟩

lemma exterior_natural (i : Arrow P Q) (x : KR0 Q.action) (y : KR0 balancedSphere.action) :
    pullKR (along i) (exterior Q.action x y) = exterior P.action (pullKR i.toMap x) y := by
  refine onGenerators ((pullKR (along i)).comp (exterior Q.action x))
    (exterior P.action (pullKR i.toMap x)) ?_ y
  intro L
  refine onGenerators ((pullKR (along i)).comp ((exterior Q.action).flip (ofBundle _ L)))
    (((exterior P.action).flip (ofBundle _ L)).comp (pullKR i.toMap)) ?_ x
  intro E
  simp only [AddMonoidHom.comp_apply,AddMonoidHom.flip_apply,exterior_of]
  apply of_iso
  exact { e := fun _ => LinearEquiv.refl _ _
          intertwine := fun p v => Balanced.tensor_cast E L (i.f p.1) _ (i.eqv p.1) p.2 v
          continuous := (exteriorBundle (pull E i.toMap) L).changeChart
          inverse := (exteriorBundle (pull E i.toMap) L).changeChart }

open IndexGeometry.TOP05.Balanced (res val_res)
lemma canonical_nat (hp : Good P) (hq : Good Q) (i : Arrow P Q)
    (r : reduced Q →+ reduced P) (s : reduced (smash Q) →+ reduced (smash P))
    (hr : Induces i r) (hs : Induces (extend balancedSphere i) s) (z : reduced Q) :
    (canonical P hp).choose (r z) = s ((canonical Q hq).choose z) := by
  obtain ⟨cp,tp⟩ := hp
  obtain ⟨cq,tq⟩ := hq
  apply Balanced.pull_inj P
  let f := Descent.compose (collapseSphere Q) (along i)
  dsimp only
  rw [(canonical P ⟨cp,tp⟩).choose_spec,induced_val hr,induced_val hs,
    pull_comp (collapseSphere P) (extend balancedSphere i).toMap f (fun _ => rfl),
    ← pull_comp (along i) (collapseSphere Q) f (fun _ => rfl),
    (canonical Q ⟨cq,tq⟩).choose_spec,exterior_natural]

abbrev N := RealSpec.sphere reversedLine
abbrev twice (P : RealSpec.Pointed.{u}) := susp (smashSpace P N)
open scoped OnePoint ComplexConjugate

def join : OnePoint ℝ × OnePoint ℝ → S := fun p =>
  OnePoint.rec ∞ (fun y => OnePoint.rec ∞ (fun x => ↑(⟨x,y⟩ : ℂ)) p.2) p.1

@[simp] lemma join_inf (x : OnePoint ℝ) : join (∞,x) = ∞ := rfl
@[simp] lemma join_inf2 (x : ℝ) : join (↑x,∞) = ∞ := rfl
@[simp] lemma join_some (x y : ℝ) : join (↑x,↑y) = ↑(⟨y,x⟩ : ℂ) := rfl

lemma join_cont : Continuous join := by
  let i := Prod.map (OnePoint.some (X := ℝ)) (OnePoint.some (X := ℝ))
  have hi : Topology.IsOpenEmbedding i :=
    OnePoint.isOpenEmbedding_coe.prodMap OnePoint.isOpenEmbedding_coe
  let e := (Homeomorph.prodComm ℝ ℝ).trans Complex.equivRealProdCLM.toHomeomorph.symm
  rw [continuous_def]
  intro s hs
  let U := e ⁻¹' (((↑) : ℂ → S) ⁻¹' s)
  have ho : IsOpen U := hs.2.preimage e.continuous
  by_cases h : ∞ ∈ s
  · have hk : IsCompact Uᶜ := e.isCompact_preimage.mpr (hs.1 h)
    apply isClosed_compl_iff.mp
    convert (hk.image hi.continuous).isClosed using 1
    ext ⟨x,y⟩
    cases x using OnePoint.rec <;> cases y using OnePoint.rec <;>
      simp [i,U,Set.mem_image,Prod.map,h]
    rfl
  · convert hi.isOpenMap U ho using 1
    ext ⟨x,y⟩
    cases x using OnePoint.rec <;> cases y using OnePoint.rec <;>
      simp [i,U,Set.mem_image,Prod.map,h]
    rfl

def pairPt (P : RealSpec.Pointed.{u}) (x : P.base) (y z : OnePoint ℝ) :=
  smashPt (smashSpace P N) (pt P N x y) z

lemma pair_zero (x : P.base) (y z : OnePoint ℝ) :
    pairPt P x y z = (twice P).base.point ↔ x = P.base.point ∨ y = ∞ ∨ z = ∞ := by
  unfold pairPt
  rw [smash_zero,atPt P N x y,or_assoc]
  rfl

lemma join_zero (y z : OnePoint ℝ) : join (y,z) = ∞ ↔ y = ∞ ∨ z = ∞ := by
  cases y using OnePoint.rec <;> cases z using OnePoint.rec <;> simp

lemma pair_eq (x x' : P.base) (y z y' z' : OnePoint ℝ) :
    pairPt P x y z = pairPt P x' y' z' ↔
    pt P balancedSphere x (join (y,z)) = pt P balancedSphere x' (join (y',z')) := by
  have h (a : P.base) (b c : OnePoint ℝ) :
      pairPt P a b c = (twice P).base.point ↔
        pt P balancedSphere a (join (b,c)) = (smash P).base.point := by
    rw [pair_zero,atPt P balancedSphere a (join (b,c))]
    exact (or_congr_right (join_zero b c).symm)
  constructor
  · intro e
    rcases smash_sep e with ⟨u,rfl⟩|⟨u,v⟩
    · rcases splitPt u with ⟨rfl,rfl⟩|⟨a,b⟩
      · rfl
      · exact ((h _ _ _).mp ((pair_zero _ _ _).mpr (a.imp_right Or.inl))).trans
          ((h _ _ _).mp ((pair_zero _ _ _).mpr (b.imp_right Or.inl))).symm
    · exact ((h _ _ _).mp (smash_base u)).trans ((h _ _ _).mp (smash_base v)).symm
  · intro e
    rcases splitPt e with ⟨rfl,hh⟩|⟨a,b⟩
    · by_cases hz : join (y,z) = ∞
      · exact ((pair_zero _ _ _).2 (Or.inr ((join_zero _ _).1 hz))).trans
          ((pair_zero _ _ _).2 (Or.inr ((join_zero _ _).1 (hh.symm.trans hz)))).symm
      have hz₂ : join (y',z') ≠ ∞ := fun h => hz (hh.trans h)
      cases y using OnePoint.rec <;> cases z using OnePoint.rec <;>
        cases y' using OnePoint.rec <;> cases z' using OnePoint.rec <;>
        simp at hh hz hz₂
      obtain ⟨rfl,rfl⟩ := hh
      rfl
    · exact ((h _ _ _).mpr ((atPt _ _ _ _).mpr a)).trans
        ((h _ _ _).mpr ((atPt _ _ _ _).mpr b)).symm

lemma twiceGood (hp : Good P) : Good (twice P) :=
  goodSmash (goodSmash hp (lineGood reversedLine)) (lineGood fixedLine)

lemma merge (P : RealSpec.Pointed.{u}) (hp : Good P) :
    ∃ a : Arrow (twice P) (smash P), Function.Bijective a.f ∧
      ∀ x y z, a.f (pairPt P x y z) = pt P balancedSphere x (join (y,z)) := by
  obtain ⟨_,tt⟩ := twiceGood hp
  obtain ⟨cp,tp⟩ := hp
  let D := P.base × OnePoint ℝ × OnePoint ℝ
  let f : D → (twice P).base := fun p => pairPt P p.1 p.2.1 p.2.2
  let g : D → (smash P).base := fun p => pt P balancedSphere p.1 (join p.2)
  have c₁ : Continuous (fun p : D => pt P N p.1 p.2.1) :=
    continuous_quot_mk.comp (continuous_fst.prodMk continuous_snd.fst)
  have cf : Continuous f := continuous_quot_mk.comp (c₁.prodMk continuous_snd.snd)
  have cg : Continuous g := continuous_quot_mk.comp
    (continuous_fst.prodMk (join_cont.comp continuous_snd))
  have sf : Function.Surjective f := by
    rintro ⟨⟨x,y⟩,z⟩
    exact ⟨(x,y,z),rfl⟩
  have sg : Function.Surjective g := by
    rintro ⟨x,z⟩
    change S at z
    cases z using OnePoint.rec with
    | infty => exact ⟨(x,∞,∞),rfl⟩
    | coe z => exact ⟨(x,↑z.im,↑z.re),rfl⟩
  have he (p q : D) : f p = f q ↔ g p = g q := pair_eq _ _ _ _ _ _
  let a := g ∘ Function.surjInv sf
  have ha (p : D) : a (f p) = g p := (he _ _).mp (Function.surjInv_eq sf _)
  have ca : Continuous a := (cf.isClosedMap.isQuotientMap cf sf).continuous_iff.mpr
    (cg.congr (fun p => (ha p).symm))
  refine ⟨⟨⟨⟨a,ca⟩,?_⟩,?_⟩,⟨?_,?_⟩,fun x y z => ha (x,y,z)⟩
  · rintro ⟨⟨x,y⟩,z⟩
    change a (f (P.action.act x,N.action.act y,F.action.act z)) =
      (smash P).action.act (a (f (x,y,z)))
    rw [ha,ha]
    change OnePoint ℝ at y z
    cases y using OnePoint.rec <;> cases z using OnePoint.rec <;> rfl
  · exact ha (P.base.point,∞,∞)
  · intro x y h
    obtain ⟨p,rfl⟩ := sf x
    obtain ⟨q,rfl⟩ := sf y
    exact (he p q).mpr ((ha p).symm.trans (h.trans (ha q)))
  · intro x
    obtain ⟨p,rfl⟩ := sg x
    exact ⟨_,ha p⟩

lemma inverse_res [CompactSpace P.base] [T2Space P.base] [CompactSpace Q.base] [T2Space Q.base]
    (i : Arrow P Q) (j : Arrow Q P) (h : ∀ x, j.f (i.f x) = x) (z : reduced P) :
    res i (res j z) = z := by
  apply Subtype.ext
  let k : Map P.action P.action := ⟨ContinuousMap.id _,fun _ => rfl⟩
  rw [val_res,val_res,pull_comp i.toMap j.toMap k h]
  exact Balanced.pull_id _

lemma res_bijective [CompactSpace P.base] [T2Space P.base] [CompactSpace Q.base] [T2Space Q.base]
    (i : Arrow P Q) (hi : Function.Bijective i.f) : Function.Bijective (res i) := by
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective i.f hi) i.f.continuous
  let j : Arrow Q P := {
    f := ⟨e.symm,e.symm.continuous⟩
    eqv := by
      intro y
      apply e.injective
      change e (e.symm _) = _
      rw [e.apply_symm_apply]
      exact ((i.eqv (e.symm y)).trans (congrArg Q.action.act (e.apply_symm_apply y))).symm
    pt := e.injective ((e.apply_symm_apply _).trans i.pt.symm) }
  exact ⟨Function.LeftInverse.injective (show Function.LeftInverse (res j) (res i)
      from inverse_res j i e.apply_symm_apply),
    Function.RightInverse.surjective (show Function.RightInverse (res j) (res i)
      from inverse_res i j e.symm_apply_apply)⟩

def merged (P : RealSpec.Pointed.{u}) (hp : Good P) : reduced (smash P) ≃+ reduced (twice P) := by
  obtain ⟨c,t⟩ := twiceGood hp
  haveI := hp.1
  haveI := hp.2
  exact AddEquiv.ofBijective _ (res_bijective (merge P hp).choose (merge P hp).choose_spec.1)

lemma merge_nat (hp : Good P) (hq : Good Q) (i : Arrow P Q)
    [CompactSpace Q.base] [T2Space Q.base]
    [CompactSpace (twice Q).base] [T2Space (twice Q).base] (z : reduced (smash Q)) :
    merged P hp (res (extend balancedSphere i) z) =
      res (extend F (extend N i)) (merged Q hq z) := by
  have := hp.1
  have := hp.2
  obtain ⟨c,t⟩ := twiceGood hp
  let a := (merge P hp).choose
  let b := (merge Q hq).choose
  let j := extend balancedSphere i
  let k := extend F (extend N i)
  have comm : ∀ x, j.f (a.f x) = b.f (k.f x) := by
    rintro ⟨⟨x,y⟩,w⟩
    change j.f (a.f (pairPt P x y w)) = b.f (pairPt Q (i.f x) y w)
    exact (congrArg j.f ((merge P hp).choose_spec.2 x y w)).trans
      ((merge Q hq).choose_spec.2 (i.f x) y w).symm
  change res a (res j z) = res k (res b z)
  apply Subtype.ext
  rw [val_res,val_res,val_res,val_res,
    pull_comp a.toMap j.toMap (Descent.compose b.toMap k.toMap) comm,
    pull_comp k.toMap b.toMap (Descent.compose b.toMap k.toMap) (fun _ => rfl)]

lemma start (T : RealSpec.Pointed.{0}) : Compare.{u} T N 0 1 := by
  refine ⟨fun X h => ((canonical X h).choose).trans (merged X h),?_⟩
  intro X Y hx hy i
  have := hy.1
  have := hy.2
  obtain ⟨c,t⟩ := twiceGood hy
  let j : Arrow (twice X) (twice Y) := extend F (extend N i)
  have ri := induces i
  have rj := induces j
  refine ⟨ri.choose,rj.choose,ri.choose_spec,rj.choose_spec,?_⟩
  intro z
  have hc := canonical_nat hx hy i _ _ (induces i).choose_spec
    (induces (extend balancedSphere i)).choose_spec z
  exact (congrArg (merged X hx) hc).trans (merge_nat hx hy i _)

lemma positive (n : ℕ) : Compare.{u} N N n (n+1) := by
  induction n with
  | zero => exact start N
  | succ n ih =>
    obtain ⟨e,he⟩ := ih
    exact ⟨fun X hx => e (smashSpace X N) (goodSmash hx (lineGood reversedLine)),
      fun hx hy i => he (goodSmash hx (lineGood reversedLine))
        (goodSmash hy (lineGood reversedLine)) (extend N i)⟩

theorem transport : transportType.{u} := by
  intro q
  cases q with
  | negSucc n => exact negative n
  | ofNat n =>
    apply compare_exact
    unfold dir
    rw [ite_eq_right (by simp : ¬ Int.ofNat n + 1 ≤ 0),
      show (Int.ofNat n + 1).natAbs = n+1 by simp; omega]
    cases n with
    | zero => exact start _
    | succ n =>
      rw [ite_eq_right (by simp : ¬ Int.ofNat (n+1) ≤ 0)]
      exact positive _

def line : Arrow F balancedSphere where
  f := ⟨fun x => join (↑(0 : ℝ),x),join_cont.comp (continuous_const.prodMk continuous_id)⟩
  eqv x := by
    change OnePoint ℝ at x
    cases x using OnePoint.rec with
    | infty => rfl
    | coe x => exact congrArg OnePoint.some (Complex.conj_ofReal x).symm
  pt := rfl

def u (x : OnePoint ℝ) : ℂ := OnePoint.rec 1 (fun t => (t : ℂ)) x
def v (x : OnePoint ℝ) : ℂ := OnePoint.rec 0 (fun _ => 1) x

lemma coeff_cont (j : OnePoint ℝ) (a b : ℂ) :
    ContinuousOn (fun x : OnePoint ℝ => (weight (line.f j) (line.f x))⁻¹ *
      (u x * a + v x * b)) (line.f ⁻¹' domain (line.f j)) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  cases j using OnePoint.rec with
  | coe j =>
    cases x using OnePoint.rec with
    | infty => exact (hx rfl).elim
    | coe x =>
      rw [OnePoint.continuousAt_coe]
      change ContinuousAt (fun y : ℝ => (1 : ℂ)⁻¹ * ((y : ℂ) * a + 1 * b)) x
      fun_prop
  | infty =>
    cases x using OnePoint.rec with
    | coe x =>
      have hn : (x : ℂ) ≠ 0 := fun e => hx (congrArg OnePoint.some e)
      rw [OnePoint.continuousAt_coe]
      change ContinuousAt (fun y : ℝ => (y : ℂ)⁻¹ * ((y : ℂ) * a + 1 * b)) x
      fun_prop (disch := exact hn)
    | infty =>
      rw [OnePoint.continuousAt_infty',Filter.coclosedCompact_eq_cocompact,
        ← Metric.cobounded_eq_cocompact]
      change Filter.Tendsto (fun y : ℝ => (y : ℂ)⁻¹ * ((y : ℂ) * a + 1 * b))
        _ (nhds ((1 : ℂ)⁻¹ * (1 * a + 0 * b)))
      simp only [inv_one,one_mul,zero_mul,add_zero]
      have ht := (Complex.continuous_ofReal.tendsto 0).comp (Filter.tendsto_inv₀_cobounded (α := ℝ))
      have h := (tendsto_const_nhds (x := a)).add (ht.mul_const b)
      simp only [Complex.ofReal_zero,zero_mul,add_zero] at h
      apply h.congr'
      filter_upwards [Bornology.eventually_ne_cobounded (0 : ℝ)] with y hy
      simp only [Function.comp_apply,Complex.ofReal_inv,mul_add,
        inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hy)]

def frame (x : OnePoint ℝ) : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) where
  toFun w := (u x * w.1 + v x * (-w.2),u x * w.2 + v x * w.1)
  map_add' := by intros; ext <;> simp <;> ring
  map_smul' := by intros; apply Prod.ext <;> simp <;> ring

lemma frame_bij (x : OnePoint ℝ) : Function.Bijective (frame x) := by
  suffices Function.Injective (frame x) from ⟨this,(LinearMap.injective_iff_surjective).mp this⟩
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨a,b⟩ h
  cases x using OnePoint.rec with
  | infty =>
    change (1*a + 0*(-b),1*b + 0*a) = (0,0) at h
    simpa using h
  | coe x =>
    change ((x : ℂ)*a + 1*(-b),(x : ℂ)*b + 1*a) = (0,0) at h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    have hn : (x : ℂ)^2 + 1 ≠ 0 := by exact_mod_cast (show x^2 + 1 ≠ 0 by positivity)
    have ha : a = 0 := (mul_eq_zero.mp (show ((x : ℂ)^2+1)*a = 0 by
      linear_combination (x : ℂ) * h₁ + h₂)).resolve_left hn
    have hb : b = 0 := (mul_eq_zero.mp (show ((x : ℂ)^2+1)*b = 0 by
      linear_combination (x : ℂ) * h₂ - h₁)).resolve_left hn
    exact Prod.ext ha hb

abbrev L := pull H line.toMap
abbrev O := pull (one _) line.toMap

lemma doubleLine : Nonempty (Iso (directSum O O) (directSum L L)) := by
  refine ⟨isoOfBijective ⟨fun x => frame x,?_,?_⟩ frame_bij⟩
  · intro x w
    have hO (a : ℂ) : O.lift x a = conj a := eq_of_heq (liftPull_heq (one _) line.toMap x a)
    have hL (a : ℂ) : L.lift x a = conj a := eq_of_heq (liftPull_heq H line.toMap x a)
    have hu : conj (u x) = u x := by
      change OnePoint ℝ at x
      cases x using OnePoint.rec with
      | infty => exact map_one _
      | coe t => exact Complex.conj_ofReal t
    have hv : conj (v x) = v x := by
      change OnePoint ℝ at x
      cases x using OnePoint.rec with
      | infty => exact map_zero _
      | coe t => exact map_one _
    have ha : F.action.act x = x := by
      change OnePoint ℝ at x
      cases x using OnePoint.rec <;> rfl
    change frame (F.action.act x) (O.lift x w.1,O.lift x w.2) =
      (L.lift x (frame x w).1,L.lift x (frame x w).2)
    erw [ha,hO,hO,hL,hL]
    change ℂ × ℂ at w
    simp only [frame,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_mul,map_neg,hu,hv]
    rfl
  · intro i j w
    exact ((coeff_cont j w.1 (-w.2)).prodMk (coeff_cont j w.2 w.1)).mono (fun _ h => h.2.1)

theorem mobius : mobiusType := by
  let : CompactSpace balancedSphere.base := inferInstanceAs (CompactSpace S)
  let : T2Space balancedSphere.base := inferInstanceAs (T2Space S)
  obtain ⟨cf,tf⟩ := lineGood fixedLine
  let r := res line
  refine ⟨r b,⟨line,r,fun _ => rfl,(induces line).choose_spec,rfl⟩,?_⟩
  have h := of_iso doubleLine.some
  rw [of_sum,of_sum] at h
  apply Subtype.ext
  change (res line b).val + (res line b).val = 0
  rw [val_res]
  change pullKR _ (ofBundle _ H - ofBundle _ (one _)) +
    pullKR _ (ofBundle _ H - ofBundle _ (one _)) = 0
  rw [map_sub,pulls,pulls,sub_add_sub_comm,sub_eq_zero]
  exact h.symm

section Boundary
open Descent
variable {P' Q' R' : RealSpec.Pointed.{u}}
  {i : Arrow P Q} {p : Arrow Q R} {i' : Arrow P' Q'} {p' : Arrow Q' R'}

lemma natural_frame {n : ℕ} {g : Auto P'.action n} {G : RealBundle R'.action}
    (a : Arrow P P') (d : Arrow Q Q') (e : Arrow R R')
    (left : ∀ x, d.f (i.f x) = i'.f (a.f x)) (right : ∀ y, p'.f (d.f y) = e.f (p.f y))
    (h : Framed i' p' g G) : Framed i p (autoPull a.toMap g) (pull G e.toMap) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := rebase G p'.toMap d.toMap e.toMap p.toMap right
  let m := isoTrans (isoSymm (pullTriv d.toMap n)) (isoTrans (pullIso k d.toMap) l)
  have hm (y : Q.base) (w : Vec n) : HEq (m.e y w) (k.e (d.f y) w) :=
    hl y (k.e (d.f y) w)
  refine ⟨m,fun x w => (hm _ _).trans (HEq.trans ?_ (hm _ _).symm)⟩
  change HEq (k.e (d.f (i.f x)) w) (k.e (d.f Q.base.point) (g.e (a.f x) w))
  rw [left,d.pt]
  exact hk _ _

lemma natural_rep [CompactSpace P'.base] [T2Space P'.base]
    [CompactSpace R.base] [T2Space R.base]
    [CompactSpace Q'.base] [T2Space Q'.base]
    [CompactSpace R'.base] [T2Space R'.base]
    [CompactSpace P.base] [T2Space P.base]
    (a : Arrow P P') (d : Arrow Q Q') (e : Arrow R R')
    (left : ∀ x, d.f (i.f x) = i'.f (a.f x)) (right : ∀ y, p'.f (d.f y) = e.f (p.f y))
    {c : LoopParam} {z : reduced (susp P')} {w : reduced R'}
    {r : reduced (susp P') →+ reduced (susp P)} {s : reduced R' →+ reduced R}
    (hr : Induces (extend F a) r) (hs : Induces e s)
    (h : Represents i' p' c z w) : Represents i p c (r z) (s w) := by
  obtain ⟨n,g,H,G,l,k,hg,h₁,h₀,hk,hz,hw⟩ := h
  have hc : Clutch c g H := ⟨l,h₁,h₀⟩
  let u := autoPull a.toMap g
  obtain ⟨l',hl₁,hl₀⟩ := hc.restrict (i := a) (g := u) (fun _ _ => rfl)
  obtain ⟨k',hk'⟩ := natural_frame (g := g) (G := G) a d e left right ⟨k,hk⟩
  refine ⟨n,u,_,_,l',k',?_,hl₁,hl₀,hk',?_,?_⟩
  · intro v
    change g.e (a.f P.base.point) v = v
    erw [a.pt,hg]
  · let : CompactSpace (susp P').base := compactSusp _
    let : CompactSpace (susp P).base := compactSusp _
    let : T2Space (susp P).base := hausSusp _
    let : T2Space (susp P').base := hausSusp _
    have hl : Induces (Sequence.lift a) r := by
      obtain ⟨q,hq,h⟩ := hr
      exact ⟨q,hq,h⟩
    rw [induced_val hl,hz,map_sub,pulls,pulls,of_iso (pullTriv _ _)]
  · rw [induced_val hs,hw,map_sub,pulls,pulls,of_iso (pullTriv _ _)]

lemma square_lifts (T : RealSpec.Pointed.{0}) (n : ℕ)
    (a : Arrow P P') (d : Arrow Q Q')
    (left : ∀ x, d.f (i.f x) = i'.f (a.f x)) :
    ∀ x, (lifts T n d).f ((lifts T n i).f x) = (lifts T n i').f ((lifts T n a).f x) := by
  induction n generalizing P P' Q Q' with
  | zero => exact left
  | succ n ih =>
    apply ih (i := extend T i) (i' := extend T i') (extend T a) (extend T d)
    rintro ⟨x,z⟩
    exact congrArg (fun y => pt Q' T y z) (left x)

end Boundary

lemma unique_pull (_hq : Good Q) {i : Arrow P Q}
    {a b : reduced Q →+ reduced P} (ha : Induces i a) (hb : Induces i b) : a = b := by
  obtain ⟨l,hl,ha'⟩ := ha
  obtain ⟨m,hm,hb'⟩ := hb
  have e : l = m := AddMonoidHom.ext (onGenerators l m (fun E => (hl E).trans (hm E).symm))
  exact AddMonoidHom.ext fun z => Subtype.ext ((ha' z).trans
    ((DFunLike.congr_fun e z.val).trans (hb' z).symm))

def pullAt (q : ℤ) (hq : Good Q) (i : Arrow P Q) : graded q Q →+ graded q P :=
  letI := (suspendedGood q hq).1
  letI := (suspendedGood q hq).2
  res (AntipodalSpec.shift q i)

lemma pullAt_spec (q : ℤ) (hq : Good Q) (i : Arrow P Q) :
    Induces (AntipodalSpec.shift q i) (pullAt q hq i) := by
  obtain ⟨c,t⟩ := suspendedGood q hq
  exact (induces _).choose_spec

lemma goodA : Good A := by
  let : CompactSpace AntipodalSpec.rim.set := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : V) 1)
  let D : Locus (subAction AntipodalSpec.rim) := ⟨∅,isClosed_empty,fun _ h => h.elim⟩
  exact ⟨quotient_compact D,quotient_haus D⟩

lemma goodB : Good B :=
  ⟨inferInstanceAs (CompactSpace (OnePoint V)),inferInstanceAs (T2Space (OnePoint V))⟩

structure DiskFamily (D : RealSpec.Pointed.{0}) where
  good : Good D
  inc : ∀ X : RealSpec.Pointed.{u}, Arrow (smashSpace X A) (smashSpace X D)
  crush : ∀ X : RealSpec.Pointed.{u}, Arrow (smashSpace X D) (smashSpace X B)
  cofiber : ∀ X, Cofiber (inc X) (crush X)
  left : ∀ {X Y} (i : Arrow X Y) x,
    (extend D i).f ((inc X).f x) = (inc Y).f ((extend A i).f x)
  right : ∀ {X Y} (i : Arrow X Y) x,
    (crush Y).f ((extend D i).f x) = (extend B i).f ((crush X).f x)
  retract : ∀ (X : RealSpec.Pointed.{u}) (hx : Good X) (q : ℤ),
    ∃ (p : Arrow (smashSpace X A) X)
      (e : graded q X ≃+ graded q (smashSpace X D)),
      (∀ x a, p.f (pt X A x ((ins _).f a)) = x) ∧
      Induces (AntipodalSpec.shift q p)
        ((pullAt q (goodSmash hx good) (inc X)).comp e.toAddMonoidHom) ∧
      (∀ z, pullAt q (goodSmash hx goodB) (crush X) z =
        e (pullAt q (goodSmash hx goodB) (origin X) z))

lemma shiftedCofiber {i : Arrow P Q} {p : Arrow Q R} (q : ℤ) (h : Cofiber i p) :
    Cofiber (AntipodalSpec.shift q i) (AntipodalSpec.shift q p) := repCofiber _ _ h

section Family
variable {D : RealSpec.Pointed.{0}} (M : DiskFamily.{u} D)

lemma disk_zero (h : zeroType.{u}) (q : ℤ) (hx : Good P) :
    pullAt q (goodSmash hx goodB) (M.crush P) = 0 := by
  obtain ⟨_,e,_,_,he⟩ := M.retract P hx q
  have hz := unique_pull (suspendedGood q (goodSmash hx goodB))
    (pullAt_spec q (goodSmash hx goodB) (origin P)) (h q P hx)
  apply AddMonoidHom.ext
  intro z
  rw [he,hz,AddMonoidHom.zero_apply,map_zero,AddMonoidHom.zero_apply]

lemma disk_inj (h : zeroType.{u}) (q : ℤ) (hx : Good P) :
    Function.Injective (pullAt q (goodSmash hx M.good) (M.inc P)) := by
  obtain ⟨ca,ta⟩ := suspendedGood q (goodSmash hx goodA)
  obtain ⟨cd,td⟩ := suspendedGood q (goodSmash hx M.good)
  obtain ⟨cb,tb⟩ := suspendedGood q (goodSmash hx goodB)
  have hh := (shiftedCofiber q (M.cofiber P)).absolute
    (pullAt_spec q (goodSmash hx M.good) (M.inc P))
    (pullAt_spec q (goodSmash hx goodB) (M.crush P))
  intro x y he
  obtain ⟨z,hz⟩ := (hh (x-y)).mp (by rw [map_sub,he,sub_self])
  exact sub_eq_zero.mp (hz.symm.trans (DFunLike.congr_fun (disk_zero M h q hx) z))

open AntipodalSpec (shift)
lemma boundary_exists (q : ℤ) (hx : Good P) :
    ∃ d : reduced (susp (suspended (q+1) (smashSpace P A))) →+ graded (q+1) (smashSpace P B),
      ∀ z w, d z = w ↔ Represents (shift (q+1) (M.inc P))
      (shift (q+1) (M.crush P)) loop z w := by
  obtain ⟨ca,ta⟩ := suspendedGood (q+1) (goodSmash hx goodA)
  obtain ⟨cd,td⟩ := suspendedGood (q+1) (goodSmash hx M.good)
  obtain ⟨cb,tb⟩ := suspendedGood (q+1) (goodSmash hx goodB)
  obtain ⟨d,hd⟩ := (shiftedCofiber (q+1) (M.cofiber P)).boundary loop
  exact ⟨d,hd⟩

def delta (q : ℤ) (e : Transport.{u} q) : Delta.{u} q :=
  fun X hx => (boundary_exists M q hx).choose.comp
    (e (smashSpace X A) (goodSmash hx goodA)).toAddMonoidHom

lemma disk_exact (h : zeroType.{u}) (q : ℤ) (e : Transport.{u} q) (he : Natural q e)
    (hx : Good P) :
    Function.Exact (pullAt q (goodSmash hx M.good) (M.inc P)) (delta M q e P hx) ∧
    Function.Surjective (delta M q e P hx) := by
  obtain ⟨ca,ta⟩ := suspendedGood (q+1) (goodSmash hx goodA)
  obtain ⟨cd,td⟩ := suspendedGood (q+1) (goodSmash hx M.good)
  obtain ⟨cb,tb⟩ := suspendedGood (q+1) (goodSmash hx goodB)
  have hc := shiftedCofiber (q+1) (M.cofiber P)
  let g := e (smashSpace P A) (goodSmash hx goodA)
  have hd (x) (y) : delta M q e P hx x = y ↔
      Represents (shift (q+1) (M.inc P)) (shift (q+1) (M.crush P)) loop (g x) y :=
    (boundary_exists M q hx).choose_spec _ _
  constructor
  · obtain ⟨r,s,hr,hs,comm⟩ := he (goodSmash hx goodA) (goodSmash hx M.good) (M.inc P)
    have hri := unique_pull (suspendedGood q (goodSmash hx M.good)) hr
      (pullAt_spec q (goodSmash hx M.good) (M.inc P))
    subst r
    have hl : Induces (Sequence.lift (shift (q+1) (M.inc P))) s := by
      obtain ⟨l,hl,hs'⟩ := hs
      exact ⟨l,hl,hs'⟩
    intro x
    rw [hd,hc.range hl]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := (e _ (goodSmash hx M.good)).surjective y
      exact ⟨z,g.injective ((comm z).trans hy)⟩
    · rintro ⟨z,rfl⟩
      exact ⟨_,(comm z).symm⟩
  · intro z
    have hz := disk_zero M h (q+1) hx
    have hf := pullAt_spec (q+1) (goodSmash hx goodB) (M.crush P)
    rw [hz] at hf
    obtain ⟨x,hx'⟩ := (hc.relative loop hf z).mp rfl
    obtain ⟨y,rfl⟩ := g.surjective x
    exact ⟨y,(hd _ _).mpr hx'⟩

lemma disk_natural (q : ℤ) (e : Transport.{u} q) (he : Natural q e)
    (hx : Good P) (hy : Good Q) (i : Arrow P Q) (z : graded q (smashSpace Q A)) :
    delta M q e P hx (pullAt q (goodSmash hy goodA) (extend A i) z) =
    pullAt (q+1) (goodSmash hy goodB) (extend B i) (delta M q e Q hy z) := by
  obtain ⟨ca,ta⟩ := suspendedGood (q+1) (goodSmash hx goodA)
  obtain ⟨cb,tb⟩ := suspendedGood (q+1) (goodSmash hx goodB)
  obtain ⟨ca',ta'⟩ := suspendedGood (q+1) (goodSmash hy goodA)
  obtain ⟨cb',tb'⟩ := suspendedGood (q+1) (goodSmash hy goodB)
  obtain ⟨cd',td'⟩ := suspendedGood (q+1) (goodSmash hy M.good)
  obtain ⟨r,s,hr,hs,comm⟩ := he (goodSmash hx goodA) (goodSmash hy goodA) (extend A i)
  have hri := unique_pull (suspendedGood q (goodSmash hy goodA)) hr
    (pullAt_spec q (goodSmash hy goodA) (extend A i))
  subst r
  have hrep := ((boundary_exists M q hy).choose_spec
    (e _ (goodSmash hy goodA) z) _).mp rfl
  apply ((boundary_exists M q hx).choose_spec (e _ (goodSmash hx goodA)
    (pullAt q (goodSmash hy goodA) (extend A i) z)) _).mpr
  rw [comm]
  refine natural_rep (shift (q+1) (extend A i)) (shift (q+1) (extend D i))
    (shift (q+1) (extend B i)) ?_ ?_ hs
    (pullAt_spec (q+1) (goodSmash hy goodB) (extend B i)) hrep
  · exact square_lifts _ _ _ _ (M.left i)
  · exact fun x => (square_lifts (dir (q+1)) (q+1).natAbs _ _ (fun y => (M.right i y).symm) x).symm

theorem short_of_disk (h : zeroType.{u}) (m : DiskFamily.{u} D) : shortType.{u} := by
  intro q
  obtain ⟨e,he⟩ := transport.{u} q
  refine ⟨delta m q e,?_,?_⟩
  · intro X hx
    obtain ⟨p,l,hp,hl,_⟩ := m.retract X hx q
    obtain ⟨hex,hs⟩ := disk_exact m h q e he.1 hx
    refine ⟨p,_,hp,hl,(disk_inj m h q hx).comp l.injective,?_,hs⟩
    intro z
    rw [hex z]
    constructor
    · rintro ⟨w,rfl⟩
      obtain ⟨x,rfl⟩ := l.surjective w
      exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨l x,rfl⟩
  · intro X Y hx hy i
    exact ⟨_,_,pullAt_spec q (goodSmash hy goodA) (extend A i),
      pullAt_spec (q+1) (goodSmash hy goodB) (extend B i),disk_natural m q e he.1 hx hy i⟩
end Family

namespace Disk
open Metric
abbrev Ball := ↥(closedBall (0 : V) 1)
def antipode (x : Ball) : Ball := ⟨-x.val,by simpa only [mem_closedBall, dist_zero_right, norm_neg] using x.property⟩
abbrev starPt := (Sum.inr PUnit.unit : Ball ⊕ (PUnit : Type))
def D : RealSpec.Pointed.{0} where
  base := based (Ball ⊕ (PUnit : Type)) starPt
  action := {
    act := Sum.map antipode id
    cont := (continuous_subtype_val.neg.subtype_mk _).sumMap continuous_id
    square := by
      rintro (x|x)
      · exact congrArg Sum.inl (Subtype.ext (neg_neg x.val))
      · rfl }
  fixed := rfl

lemma good : Good D :=
  ⟨inferInstanceAs (CompactSpace (Ball ⊕ (PUnit : Type))),
   inferInstanceAs (T2Space (Ball ⊕ (PUnit : Type)))⟩

def onRim (x : AntipodalSpec.rim.set) : Ball :=
  ⟨x.val,Metric.sphere_subset_closedBall x.property⟩

def edge : Map (subAction AntipodalSpec.rim) D.action :=
  ⟨⟨fun x => Sum.inl (onRim x),continuous_inl.comp (continuous_subtype_val.subtype_mk _)⟩,
    fun _ => rfl⟩

def attach : Arrow A D := (extendAdded (P := D) edge).choose
lemma attached (x : AntipodalSpec.rim.set) :
    attach.f ((ins _).f x) = Sum.inl (onRim x) := (extendAdded (P := D) edge).choose_spec x

def inside (x : V) : Ball := Set.inclusion ball_subset_closedBall (Homeomorph.unitBall x)

lemma open_inside : Topology.IsOpenEmbedding inside :=
  (Topology.IsOpenEmbedding.inclusion ball_subset_closedBall
    (isOpen_ball.preimage continuous_subtype_val)).comp Homeomorph.unitBall.isOpenEmbedding

lemma inside_neg (x : V) : inside (-x) = antipode (inside x) := by
  apply Subtype.ext
  change (Real.sqrt (1 + ‖-x‖ ^ 2))⁻¹ • (-x) = -((Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • x)
  rw [norm_neg,smul_neg]

lemma disk_cases (x : Ball) : (∃ v, inside v = x) ∨ ∃ a, onRim a = x := by
  rcases (mem_closedBall.mp x.property).lt_or_eq with h|h
  · obtain ⟨v,hv⟩ := (Homeomorph.unitBall (E := V)).surjective ⟨x.val,mem_ball.mpr h⟩
    exact Or.inl ⟨v,congrArg (Set.inclusion ball_subset_closedBall) hv⟩
  · exact Or.inr ⟨⟨x.val,h⟩,rfl⟩

open Classical in
def radial (x : Ball) : OnePoint V :=
  if h : ∃ v, inside v = x then ↑h.choose else ∞

lemma radial_in (v : V) : radial (inside v) = ↑v := by
  have h : ∃ w, inside w = inside v := ⟨_,rfl⟩
  rw [radial,dite_eq_left h,open_inside.injective h.choose_spec]

lemma radial_edge (a : AntipodalSpec.rim.set) : radial (onRim a) = ∞ := by
  apply dite_eq_right
  rintro ⟨v,e⟩
  have hv := (Homeomorph.unitBall v).property
  have ha : dist a.val 0 = 1 := a.property
  have he : (Homeomorph.unitBall v).val = a.val := congrArg Subtype.val e
  rw [mem_ball,he,ha] at hv
  exact lt_irrefl _ hv

lemma radial_cont : Continuous radial := by
  rw [continuous_def]
  intro s hs
  let U := ((↑) : V → OnePoint V) ⁻¹' s
  by_cases h : ∞ ∈ s
  · apply isClosed_compl_iff.mp
    convert ((hs.1 h).image open_inside.continuous).isClosed using 1
    ext x
    constructor
    · intro hx
      rcases disk_cases x with ⟨v,rfl⟩|⟨a,rfl⟩
      · exact ⟨v,by change radial _ ∉ s at hx; rwa [radial_in] at hx,rfl⟩
      · exact (hx (show radial (onRim a) ∈ s by rwa [radial_edge])).elim
    · rintro ⟨v,hv,rfl⟩
      change radial _ ∉ s
      rw [radial_in]
      exact hv
  · convert open_inside.isOpenMap U hs.2 using 1
    ext x
    constructor
    · intro hx
      rcases disk_cases x with ⟨v,rfl⟩|⟨a,rfl⟩
      · exact ⟨v,by change radial _ ∈ s at hx; rwa [radial_in] at hx,rfl⟩
      · exact (h (by change radial _ ∈ s at hx; rwa [radial_edge] at hx)).elim
    · rintro ⟨v,hv,rfl⟩
      change radial _ ∈ s
      rw [radial_in]
      exact hv

def collapseDisk : Arrow D B where
  f := ⟨Sum.elim radial (fun _ => ∞),continuous_sum_dom.mpr ⟨radial_cont,continuous_const⟩⟩
  eqv := by
    rintro (x|x)
    · change radial (antipode x) = OnePoint.map Neg.neg (radial x)
      rcases disk_cases x with ⟨v,rfl⟩|⟨a,rfl⟩
      · rw [← inside_neg,radial_in,radial_in]
        rfl
      · change radial (onRim ((subAction AntipodalSpec.rim).act a)) = _
        rw [radial_edge,radial_edge]
        rfl
    · rfl
  pt := rfl

lemma casesA (x : A.base) :
    x = A.base.point ∨ ∃ a : AntipodalSpec.rim.set, (ins _).f a = x :=
  quotient_cover (t := subAction AntipodalSpec.rim) ⟨∅,isClosed_empty,fun _ h => h.elim⟩ x

lemma collapsed (x : A.base) : collapseDisk.f (attach.f x) = B.base.point := by
  rcases casesA x with rfl | ⟨a,rfl⟩
  · rw [attach.pt,collapseDisk.pt]
  · rw [attached]
    exact radial_edge a

lemma cofiber : Cofiber attach collapseDisk := by
  constructor
  · intro x y h
    rcases casesA x with rfl|⟨a,rfl⟩ <;> rcases casesA y with rfl|⟨b,rfl⟩
    · rfl
    · rw [attach.pt,attached] at h
      cases h
    · rw [attach.pt,attached] at h
      cases h
    · rw [attached,attached] at h
      exact congrArg (ins _).f (Subtype.ext (congrArg (fun x : Ball => x.val) (Sum.inl.inj h)))
  · intro x
    change OnePoint V at x
    cases x using OnePoint.rec with
    | infty => exact ⟨_,collapseDisk.pt⟩
    | coe v => exact ⟨Sum.inl (inside v),radial_in v⟩
  · intro x
    constructor
    · intro h
      rcases x with x|⟨⟩
      · rcases disk_cases x with ⟨v,rfl⟩|⟨a,rfl⟩
        · exact (OnePoint.coe_ne_infty v ((radial_in v).symm.trans h)).elim
        · exact ⟨_,attached a⟩
      · exact ⟨_,attach.pt⟩
    · rintro ⟨x,rfl⟩
      exact collapsed x
  · rintro (x|⟨⟩) (y|⟨⟩) h
    · change radial x = radial y at h
      rcases disk_cases x with ⟨v,rfl⟩|⟨a,rfl⟩
      · rcases disk_cases y with ⟨w,rfl⟩|⟨a,rfl⟩
        · rw [radial_in,radial_in] at h
          rw [OnePoint.coe_injective h]
          exact Or.inl rfl
        · exact Or.inr (h.trans (radial_edge a))
      · exact Or.inr (radial_edge a)
    · exact Or.inr h
    · exact Or.inr rfl
    · exact Or.inl rfl
end Disk

variable {U W : RealSpec.Pointed.{0}}
def tensorRight (P : RealSpec.Pointed.{u}) (i : Arrow T U) :
    Arrow (smashSpace P T) (smashSpace P U) := by
  let f : P.base × T.base → P.base × U.base := Prod.map id i.f
  have w : Set.MapsTo f (axes P T) (axes P U) :=
    fun _ h => h.imp_right (fun e => (congrArg i.f e).trans i.pt)
  have h : ∀ a b, collapseRel (· ∈ axes P T) a b → collapseRel (· ∈ axes P U) (f a) (f b) :=
    fun _ _ e => ⟨w e.1,w e.2⟩
  refine ⟨⟨⟨Quot.map f h,continuous_quot_map h (continuous_id.prodMap i.f.continuous)⟩,?_⟩,?_⟩
  · rintro ⟨x,z⟩
    exact congrArg (pt P U (P.action.act x)) (i.eqv z)
  · exact (atPt P U P.base.point (i.f T.base.point)).mpr (Or.inl rfl)

lemma tensorCofiber (P : RealSpec.Pointed.{u}) {i : Arrow T U} {p : Arrow U W}
    (h : Cofiber i p) : Cofiber (tensorRight P i) (tensorRight P p) := by
  have base (x : P.base) (z : T.base) (e : x = P.base.point ∨ i.f z = U.base.point) :
      pt P T x z = (smashSpace P T).base.point :=
    (atPt _ _ _ _).2 (e.imp_right (fun he => h.inj (he.trans i.pt.symm)))
  constructor
  · rintro ⟨x,z⟩ ⟨y,w⟩ e
    change pt P U x (i.f z) = pt P U y (i.f w) at e
    rcases splitPt e with ⟨rfl,a⟩|⟨a,b⟩
    · exact congrArg (pt P T x) (h.inj a)
    · exact (base _ _ a).trans (base _ _ b).symm
  · rintro ⟨x,z⟩
    obtain ⟨y,rfl⟩ := h.onto z
    exact ⟨pt P U x y,rfl⟩
  · intro y₀
    constructor
    · revert y₀
      rintro ⟨y,z⟩ e
      change pt P W y (p.f z) = (smashSpace P W).base.point at e
      rcases (atPt _ _ _ _).1 e with a|a
      · exact ⟨_,(tensorRight P i).pt.trans ((atPt P U y z).2 (Or.inl a)).symm⟩
      · obtain ⟨x,rfl⟩ := (h.fiber z).1 a
        exact ⟨pt P T y x,rfl⟩
    · rintro ⟨⟨x,z⟩,rfl⟩
      exact (atPt P W x (p.f (i.f z))).2 (Or.inr ((h.fiber _).2 ⟨z,rfl⟩))
  · rintro ⟨x,z⟩ ⟨y,w⟩ e
    change pt P W x (p.f z) = pt P W y (p.f w) at e
    rcases splitPt e with ⟨rfl,a⟩|⟨a,_⟩
    · exact (h.sep z w a).imp (congrArg (pt P U x)) (fun b => (atPt P W x _).2 (Or.inr b))
    · exact Or.inr ((atPt P W _ _).2 a)

def comp {P Q R : RealSpec.Pointed.{u}} (g : Arrow Q R) (f : Arrow P Q) : Arrow P R :=
  ⟨Descent.compose g.toMap f.toMap,(congrArg g.f f.pt).trans g.pt⟩

lemma lifts_comp (T : RealSpec.Pointed.{0}) (n : ℕ) (f : Arrow P Q) (g : Arrow Q R)
    (k : Arrow P R) (h : ∀ x, g.f (f.f x) = k.f x) :
    ∀ x, (lifts T n g).f ((lifts T n f).f x) = (lifts T n k).f x := by
  induction n generalizing P Q R with
  | zero => exact h
  | succ n ih =>
    apply ih (extend T f) (extend T g) (extend T k)
    rintro ⟨x,z⟩
    exact congrArg (fun y => pt R T y z) (h x)

lemma pullAt_comp (q : ℤ) (hp : Good P) (hq : Good Q) (hr : Good R)
    (f : Arrow P Q) (g : Arrow Q R) (k : Arrow P R) (h : ∀ x, g.f (f.f x) = k.f x)
    (z : graded q R) : pullAt q hq f (pullAt q hr g z) = pullAt q hr k z := by
  obtain ⟨cp,tp⟩ := suspendedGood q hp
  obtain ⟨cq,tq⟩ := suspendedGood q hq
  obtain ⟨cr,tr⟩ := suspendedGood q hr
  exact Balanced.res_comp (shift q f) (shift q g) (shift q k) (lifts_comp _ _ _ _ _ h) z

open scoped unitInterval
def Retracts (r : Arrow P Q) (s : Arrow Q P) : Prop :=
  (∀ x, r.f (s.f x) = x) ∧
  ∃ H : Map (cylinder P.action) P.action,
    (∀ x, H.f (x,0) = s.f (r.f x)) ∧ (∀ x, H.f (x,1) = x) ∧
    ∀ t, H.f (P.base.point,t) = P.base.point

lemma move (P : RealSpec.Pointed.{u}) (T : RealSpec.Pointed.{0})
    (f : P.base → T.base → I → (smashSpace P T).base)
    (cf : Continuous (fun p : (P.base × T.base) × I => f p.1.1 p.1.2 p.2))
    (hf : ∀ x z t, (x,z) ∈ axes P T → f x z t = (smashSpace P T).base.point)
    (eqv : ∀ x z t, f (P.action.act x) (T.action.act z) t =
      (smashSpace P T).action.act (f x z t)) :
    ∃ H : Map (cylinder (smashSpace P T).action) (smashSpace P T).action,
      ∀ x z t, H.f (pt P T x z,t) = f x z t := by
  let g : C((P.base × T.base) × I,(smashSpace P T).base) := ⟨_,cf⟩
  have h : ∀ x y, collapseRel (· ∈ axes P T) x y → g.curry x = g.curry y :=
    fun x y e => ContinuousMap.ext fun t => (hf x.1 x.2 t e.1).trans (hf y.1 y.2 t e.2).symm
  let k : C((smashSpace P T).base,C(I,(smashSpace P T).base)) :=
    ⟨Quot.lift g.curry h,continuous_quot_lift _ g.curry.continuous⟩
  refine ⟨⟨k.uncurry,?_⟩,fun _ _ _ => rfl⟩
  rintro ⟨⟨x,z⟩,t⟩
  exact eqv x z t

lemma retract_extend {r : Arrow P Q} {s : Arrow Q P} (h : Retracts r s)
    (T : RealSpec.Pointed.{0}) : Retracts (extend T r) (extend T s) := by
  obtain ⟨hr,H,h₀,h₁,hp⟩ := h
  obtain ⟨K,hK⟩ := move P T (fun x z t => pt P T (H.f (x,t)) z)
    (continuous_quot_mk.comp ((H.f.continuous.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk
      continuous_fst.snd))
    (fun x z t e => (atPt _ _ _ _).2 (Or.imp_left (fun (a : x = P.base.point) => a.symm ▸ hp t) e))
    (fun x z t => congrArg (fun y => pt P T y (T.action.act z)) (H.eqv (x,t)))
  refine ⟨?_,K,?_,?_,fun t => (hK _ _ t).trans ((atPt P T _ T.base.point).2 (Or.inr rfl))⟩
  · rintro ⟨x,z⟩
    exact congrArg (fun y => pt Q T y z) (hr x)
  · rintro ⟨x,z⟩
    exact (hK x z 0).trans (congrArg (fun y => pt P T y z) (h₀ x))
  · rintro ⟨x,z⟩
    exact (hK x z 1).trans (congrArg (fun y => pt P T y z) (h₁ x))

lemma retract_lifts (T : RealSpec.Pointed.{0}) (n : ℕ) {r : Arrow P Q} {s : Arrow Q P}
    (h : Retracts r s) : Retracts (lifts T n r) (lifts T n s) := by
  induction n generalizing P Q with
  | zero => exact h
  | succ n ih => exact ih (retract_extend h T)

lemma retract_res (hp : Good P) (hq : Good Q) {r : Arrow P Q} {s : Arrow Q P}
    (h : Retracts r s) (q : ℤ) : Function.Bijective (pullAt q hq r) := by
  obtain ⟨cp,tp⟩ := suspendedGood q hp
  obtain ⟨cq,tq⟩ := suspendedGood q hq
  have hh : Retracts (shift q r) (shift q s) := retract_lifts _ _ h
  obtain ⟨hr,H,h₀,h₁,_⟩ := hh
  constructor
  · exact Function.LeftInverse.injective (show Function.LeftInverse (pullAt q hp s) (pullAt q hq r)
      from inverse_res (shift q s) (shift q r) hr)
  · intro z
    refine ⟨pullAt q hp s z,Subtype.ext ?_⟩
    rw [induced_val (pullAt_spec q hq r),induced_val (pullAt_spec q hp s),
      pull_comp _ _ (Descent.compose H (endMap _ 0)) (fun x => (h₀ x).symm),pull_homotopy]
    have hi : Descent.compose H (endMap _ 1) =
        (show Map (suspended q P).action (suspended q P).action from
          ⟨ContinuousMap.id _,fun _ => rfl⟩) := map_eq h₁
    rw [hi]
    exact Balanced.pull_id _

namespace Disk
def project (P : RealSpec.Pointed.{u}) : Arrow (smashSpace P D) P := by
  let f : P.base × D.base → P.base := fun p => Sum.elim (fun _ => p.1) (fun _ => P.base.point) p.2
  have cf : Continuous f := by
    apply Homeomorph.prodSumDistrib.symm.isQuotientMap.continuous_iff.mpr
    exact continuous_sum_dom.mpr ⟨continuous_fst,continuous_const⟩
  have h (p : P.base × D.base) (hp : p ∈ axes P D) : f p = P.base.point := by
    rcases p with ⟨x,z|⟨⟩⟩
    · exact Or.resolve_right hp (by intro h; cases h)
    · rfl
  have he : ∀ a b, collapseRel (· ∈ axes P D) a b → f a = f b :=
    fun a b e => (h a e.1).trans (h b e.2).symm
  refine ⟨⟨⟨Quot.lift f he,continuous_quot_lift _ cf⟩,?_⟩,rfl⟩
  rintro ⟨x,z|⟨⟩⟩
  · rfl
  · exact P.fixed.symm

def center : Ball := ⟨0,Metric.mem_closedBall_self zero_le_one⟩
def sectionAt (P : RealSpec.Pointed.{u}) : Arrow P (smashSpace P D) where
  f := ⟨fun x => pt P D x (Sum.inl center),continuous_quot_mk.comp
    (continuous_id.prodMk continuous_const)⟩
  eqv x := congrArg (fun y => pt P D (P.action.act x) (Sum.inl y))
    (show center = antipode center from Subtype.ext neg_zero.symm)
  pt := (atPt _ _ _ _).mpr (Or.inl rfl)

def scale (x : Ball) (t : I) : Ball := ⟨(t : ℝ) • x.val,by
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans (by simpa only [Metric.mem_closedBall,dist_zero_right] using x.property)⟩

def shrink (z : D.base) (t : I) : D.base :=
  Sum.elim (fun x => Sum.inl (scale x t)) (fun _ => starPt) z

lemma shrink_cont : Continuous (fun p : D.base × I => shrink p.1 p.2) := by
  change Continuous (fun p : (Ball ⊕ (PUnit : Type)) × I => shrink p.1 p.2)
  apply Homeomorph.sumProdDistrib.symm.isQuotientMap.continuous_iff.mpr
  have hs : Continuous (fun p : Ball × I => scale p.1 p.2) :=
    ((continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  exact continuous_sum_dom.mpr ⟨continuous_inl.comp hs,continuous_const⟩

lemma shrink_eq (z : D.base) (t : I) :
    shrink (D.action.act z) t = D.action.act (shrink z t) := by
  rcases z with x|⟨⟩
  · exact congrArg Sum.inl (show scale (antipode x) t = antipode (scale x t) from
      Subtype.ext (smul_neg (t : ℝ) x.val))
  · rfl

lemma contracts (P : RealSpec.Pointed.{u}) : Retracts (project P) (sectionAt P) := by
  obtain ⟨K,hK⟩ := move P D (fun x z t => pt P D x (shrink z t))
    (continuous_quot_mk.comp (continuous_fst.fst.prodMk
      (shrink_cont.comp (continuous_fst.snd.prodMk continuous_snd))))
    (fun x z t e => (atPt _ _ _ _).2 (Or.imp_right
      (fun (a : z = D.base.point) => congrArg (fun y => shrink y t) a) e))
    (fun x z t => congrArg (pt P D (P.action.act x)) (shrink_eq z t))
  refine ⟨fun _ => rfl,K,?_,?_,fun t => (hK _ _ t).trans ((atPt P D P.base.point _).2 (Or.inl rfl))⟩
  · rintro ⟨x,z|⟨⟩⟩
    · exact (hK x _ 0).trans (congrArg (fun y => pt P D x (Sum.inl y))
        (show scale z 0 = center from Subtype.ext (zero_smul ℝ z.val)))
    · exact (hK x _ 0).trans (((atPt P D x D.base.point).2 (Or.inr rfl)).trans
        (sectionAt P).pt.symm)
  · rintro ⟨x,z|⟨⟩⟩
    · exact (hK x _ 1).trans (congrArg (fun y => pt P D x (Sum.inl y))
        (show scale z 1 = z from Subtype.ext (one_smul ℝ z.val)))
    · exact hK x _ 1

lemma at_center : radial center = ↑(0 : V) := by
  have h : inside 0 = center := Subtype.ext Homeomorph.coe_unitBall_apply_zero
  rw [← h,radial_in]

def family : DiskFamily.{u} D where
  good := good
  inc X := tensorRight X attach
  crush X := tensorRight X collapseDisk
  cofiber X := tensorCofiber X cofiber
  left _ := by rintro ⟨x,z⟩; rfl
  right _ := by rintro ⟨x,z⟩; rfl
  retract X hx q := by
    let i := tensorRight X attach
    let p := comp (project X) i
    let hD := goodSmash hx good
    let hB := goodSmash hx goodB
    let e := AddEquiv.ofBijective _ (retract_res hD hx (contracts X) q)
    refine ⟨p,e,?_,?_,?_⟩
    · intro x a
      exact congrArg (fun y => (project X).f (pt X D x y)) (attached a)
    · have h : (pullAt q hD i).comp e.toAddMonoidHom = pullAt q hx p :=
        AddMonoidHom.ext (pullAt_comp q (goodSmash hx goodA) hD hx i (project X) p (fun _ => rfl))
      rw [h]
      exact pullAt_spec _ _ _
    · intro z
      let j := tensorRight X collapseDisk
      have hh : ∀ x, j.f ((sectionAt X).f x) = (origin X).f x :=
        fun x => congrArg (pt X B x) at_center
      have h := pullAt_comp q hx hD hB (sectionAt X) j (origin X) hh z
      have inv (w : graded q X) : pullAt q hD (sectionAt X) (e w) = w := by
        obtain ⟨cp,tp⟩ := suspendedGood q hx
        obtain ⟨cd,td⟩ := suspendedGood q hD
        have hr : Retracts (shift q (project X)) (shift q (sectionAt X)) :=
          retract_lifts _ _ (contracts X)
        exact inverse_res (shift q (sectionAt X)) (shift q (project X)) hr.1 w
      obtain ⟨w,hw⟩ := e.surjective (pullAt q hB j z)
      have he : w = pullAt q hB (origin X) z :=
        (inv w).symm.trans ((congrArg (pullAt q hD (sectionAt X)) hw).trans h)
      exact hw.symm.trans (congrArg e he)

end Disk

theorem short_of_zero (h : zeroType.{u}) : shortType.{u} := short_of_disk h Disk.family

section Swap
def swapPt (P : RealSpec.Pointed.{u}) (T U : RealSpec.Pointed.{0}) (x : P.base)
    (z : T.base) (w : U.base) := pt (smashSpace P T) U (pt P T x z) w

lemma swap_zero (x : P.base) (z : T.base) (w : U.base) :
    swapPt P T U x z w = (smashSpace (smashSpace P T) U).base.point ↔
      (x = P.base.point ∨ z = T.base.point) ∨ w = U.base.point := by
  unfold swapPt
  rw [atPt,atPt]

lemma flip_exists (hp : Good P) (ht : Good T) (hu : Good U) :
    ∃ a : Arrow (smashSpace (smashSpace P T) U) (smashSpace (smashSpace P U) T),
      ∀ x z w, a.f (swapPt P T U x z w) = swapPt P U T x w z := by
  obtain ⟨_,ts⟩ := goodSmash (goodSmash hp ht) hu
  obtain ⟨cp,tp⟩ := hp
  obtain ⟨ct,tt⟩ := ht
  obtain ⟨cu,tu⟩ := hu
  let E := P.base × T.base × U.base
  let f : E → (smashSpace (smashSpace P T) U).base := fun p => swapPt P T U p.1 p.2.1 p.2.2
  let g : E → (smashSpace (smashSpace P U) T).base := fun p => swapPt P U T p.1 p.2.2 p.2.1
  have cf₁ : Continuous (fun p : E => pt P T p.1 p.2.1) :=
    continuous_quot_mk.comp (continuous_fst.prodMk continuous_snd.fst)
  have cg₁ : Continuous (fun p : E => pt P U p.1 p.2.2) :=
    continuous_quot_mk.comp (continuous_fst.prodMk continuous_snd.snd)
  have cf : Continuous f := continuous_quot_mk.comp (cf₁.prodMk continuous_snd.snd)
  have cg : Continuous g := continuous_quot_mk.comp (cg₁.prodMk continuous_snd.fst)
  have sf : Function.Surjective f := by
    rintro ⟨⟨x,z⟩,w⟩
    exact ⟨(x,z,w),rfl⟩
  have zero (p : E) (h : f p = (smashSpace (smashSpace P T) U).base.point) :
      g p = (smashSpace (smashSpace P U) T).base.point := by
    apply (swap_zero _ _ _).mpr
    rcases (swap_zero _ _ _).mp h with (h|h)|h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have he (p q : E) (h : f p = f q) : g p = g q := by
    suffices p = q ∨ f p = (smashSpace (smashSpace P T) U).base.point by
      exact this.elim (congrArg g) (fun a => (zero p a).trans (zero q (h.symm.trans a)).symm)
    change swapPt P T U p.1 p.2.1 p.2.2 = swapPt P T U q.1 q.2.1 q.2.2 at h
    unfold swapPt at h
    rcases splitPt h with ⟨a,b⟩|⟨a,_⟩
    · rcases splitPt a with ⟨c,d⟩|⟨c,_⟩
      · exact Or.inl (Prod.ext c (Prod.ext d b))
      · exact Or.inr ((swap_zero _ _ _).2 (Or.inl c))
    · exact Or.inr ((atPt _ _ _ _).2 a)
  let a := g ∘ Function.surjInv sf
  have ha (p : E) : a (f p) = g p := he _ _ (Function.surjInv_eq sf _)
  have ca : Continuous a := (cf.isClosedMap.isQuotientMap cf sf).continuous_iff.mpr
    (cg.congr (fun p => (ha p).symm))
  refine ⟨⟨⟨⟨a,ca⟩,?_⟩,ha (P.base.point,T.base.point,U.base.point)⟩,
    fun x z w => ha (x,z,w)⟩
  rintro ⟨⟨x,z⟩,w⟩
  exact (ha (P.action.act x,T.action.act z,U.action.act w)).trans
    (congrArg (smashSpace (smashSpace P U) T).action.act (ha (x,z,w))).symm

def flip (hp : Good P) (ht : Good T) (hu : Good U) := (flip_exists hp ht hu).choose

lemma flip_val (hp : Good P) (ht : Good T) (hu : Good U) (x z w) :
    (flip hp ht hu).f (swapPt P T U x z w) = swapPt P U T x w z :=
  (flip_exists hp ht hu).choose_spec x z w
end Swap

def Factors {X Y : RealSpec.Pointed.{u}} (i : Arrow P Q) (j : Arrow X Y) : Prop :=
  ∃ (a : Arrow P X) (b : Arrow Y Q), ∀ x, b.f (j.f (a.f x)) = i.f x

def ident (P : RealSpec.Pointed.{u}) : Arrow P P :=
  ⟨⟨ContinuousMap.id _,fun _ => rfl⟩,rfl⟩

lemma Factors.refl (i : Arrow P Q) : Factors i i := ⟨ident _,ident _,fun _ => rfl⟩

variable {P' Q' P'' Q'' : RealSpec.Pointed.{u}} {i : Arrow P Q} {j : Arrow P' Q'}
  {k : Arrow P'' Q''}

lemma Factors.trans (h : Factors i j) (h' : Factors j k) : Factors i k := by
  obtain ⟨a,b,e⟩ := h
  obtain ⟨c,d,f⟩ := h'
  exact ⟨comp c a,comp b d,fun x => (congrArg b.f (f (a.f x))).trans (e x)⟩

lemma Factors.smash (h : Factors i j) (T : RealSpec.Pointed.{0}) :
    Factors (extend T i) (extend T j) := by
  obtain ⟨a,b,e⟩ := h
  refine ⟨extend T a,extend T b,?_⟩
  rintro ⟨x,z⟩
  exact congrArg (fun y => pt Q T y z) (e x)

lemma Factors.iter (h : Factors i j) (T : RealSpec.Pointed.{0}) (n : ℕ) :
    Factors (lifts T n i) (lifts T n j) := by
  induction n generalizing P Q P' Q' with
  | zero => exact h
  | succ n ih => exact ih (h.smash T)

lemma swapFactors (hp : Good P) (hq : Good Q) (ht : Good T) (hu : Good U)
    (i : Arrow P Q) : Factors (extend T (extend U i)) (extend U (extend T i)) := by
  refine ⟨flip hp hu ht,flip hq ht hu,?_⟩
  rintro ⟨⟨x,z⟩,w⟩
  exact (congrArg (fun a => (flip hq ht hu).f ((extend U (extend T i)).f a))
    (flip_val hp hu ht x z w)).trans (flip_val hq ht hu (i.f x) w z)

lemma slide (hp : Good P) (hq : Good Q) (ht : Good T) (hu : Good U)
    (i : Arrow P Q) (n : ℕ) :
    Factors (extend T (lifts U n i)) (lifts U n (extend T i)) := by
  induction n generalizing P Q with
  | zero => exact Factors.refl _
  | succ n ih =>
    exact (ih (goodSmash hp hu) (goodSmash hq hu) (extend U i)).trans
      ((swapFactors hp hq ht hu i).iter U n)

lemma fromOrigin (hp : Good P) (ht : Good T) :
    Factors (extend T (origin P)) (origin (smashSpace P T)) :=
  ⟨ident _,flip hp ht goodB,by
    rintro ⟨x,z⟩
    exact flip_val hp ht goodB x z (↑(0 : V) : OnePoint V)⟩

lemma shiftedOrigin (hp : Good P) (ht : Good T) (n : ℕ) :
    Factors (lifts T n (origin P)) (origin (rep T n P)) := by
  induction n generalizing P with
  | zero => exact Factors.refl _
  | succ n ih => exact ((fromOrigin hp ht).iter T n).trans (ih (goodSmash hp ht))

def Killed (i : Arrow P Q) : Prop := Induces i 0

lemma killed_factors (hp : Good P) (hq : Good Q) (hp' : Good P') (hq' : Good Q')
    (h : Factors i j) (hj : Killed j) : Killed i := by
  obtain ⟨a,b,e⟩ := h
  obtain ⟨cp,tp⟩ := hp
  obtain ⟨cq,tq⟩ := hq
  obtain ⟨cp',tp'⟩ := hp'
  obtain ⟨cq',tq'⟩ := hq'
  have hzero : res j = 0 := unique_pull ⟨cq',tq'⟩ (induces j).choose_spec hj
  have hri : res i = 0 := by
    apply AddMonoidHom.ext
    intro z
    have h₁ := Balanced.res_comp j b (comp b j) (fun _ => rfl) z
    have h₂ := Balanced.res_comp a (comp b j) i e z
    rw [← h₂,← h₁,hzero,AddMonoidHom.zero_apply,map_zero,AddMonoidHom.zero_apply]
  unfold Killed
  exact hri ▸ (show Induces i (res i) from (induces i).choose_spec)

lemma reflect (hp : Good P) (hq : Good Q)
    (h : Killed (extend F (extend N i))) : Killed i := by
  have := hp.1
  have := hp.2
  have := hq.1
  have := hq.2
  obtain ⟨ct,tt⟩ := twiceGood hq
  let j : Arrow (twice P) (twice Q) := extend F (extend N i)
  have hj : res j = 0 := unique_pull (twiceGood hq) (induces j).choose_spec h
  have hi : res i = 0 := by
    apply AddMonoidHom.ext
    intro z
    apply (merged P hp).injective.comp (canonical P hp).choose.injective
    change merged P hp ((canonical P hp).choose (res i z)) =
      merged P hp ((canonical P hp).choose 0)
    rw [map_zero,map_zero]
    exact (congrArg (merged P hp) (canonical_nat hp hq i _ _
      (induces i).choose_spec (induces (extend balancedSphere i)).choose_spec z)).trans
      ((merge_nat hp hq i _).trans (DFunLike.congr_fun hj _))
  unfold Killed
  exact hi ▸ (show Induces i (res i) from (induces i).choose_spec)

def Vanishes (n : ℕ) := ∀ X : RealSpec.Pointed.{u}, Good X → Killed (lifts F n (origin X))

lemma desuspend {n : ℕ} (h : Vanishes.{u} (n+1)) : Vanishes.{u} n := by
  intro X hx
  have hf : Good F := lineGood _
  have hn : Good N := lineGood _
  have hb := goodSmash hx goodB
  have hxn := goodSmash hx hn
  have h₁ := repGood hf n hx
  have h₂ := repGood hf n hb
  apply reflect h₁ h₂
  have a := (slide hx hb hn hf (origin X) n).smash F
  have b := slide hxn (goodSmash hb hn) hf hf (extend N (origin X)) n
  have c := (fromOrigin hx hn).iter F (n+1)
  exact killed_factors (twiceGood h₁) (twiceGood h₂) (repGood hf (n+1) hxn)
    (repGood hf (n+1) (goodSmash hxn goodB)) ((a.trans b).trans c)
    (h _ hxn)

lemma origin_degrees (h : Vanishes.{u} 0) : zeroType.{u} := by
  intro q X hx
  have ht : Good (dir q) := lineGood _
  have hs := suspendedGood q hx
  exact killed_factors hs (suspendedGood q (goodSmash hx goodB)) hs (goodSmash hs goodB)
    (shiftedOrigin hx ht q.natAbs) (h _ hs)

theorem zero_of_fourth (h : fourthType.{u}) : zeroType.{u} := by
  apply origin_degrees
  apply desuspend
  apply desuspend
  apply desuspend
  apply desuspend
  intro X hx
  obtain ⟨a,b,c,d,k,l,r,s,j,_,_,_,_,_,_,_,_,hj,hz⟩ := h X hx
  have he : j = 0 := by
    apply AddMonoidHom.ext
    intro z
    obtain ⟨y,rfl⟩ := r.surjective z
    obtain ⟨y,rfl⟩ := d.surjective y
    obtain ⟨y,rfl⟩ := c.surjective y
    obtain ⟨y,rfl⟩ := b.surjective y
    obtain ⟨y,rfl⟩ := a.surjective y
    exact (hz y).1.trans (hz y).2
  subst j
  exact hj

theorem short_of_fourth (h : fourthType.{u}) : shortType.{u} :=
  short_of_zero (zero_of_fourth h)

end IndexGeometry.TOP05.Antipodal

namespace IndexGeometry.TOP05.Antipodal
open AntipodalSpec RealSpec RealGluingSpec RealGluing RealGluing.Sequence
open JointGeometry.Spectra.Specs
universe u
set_option maxHeartbeats 800000
open scoped OnePoint
variable {P Q : RealSpec.Pointed.{u}}
open Topology
structure Chart (Z : Type u) [TopologicalSpace Z] (P : RealSpec.Pointed.{u}) where
  f : Z → P.base
  emb : IsOpenEmbedding f
  onto : Set.range f = {P.base.point}ᶜ

abbrev Away (P : RealSpec.Pointed.{u}) := ↥({P.base.point}ᶜ : Set P.base)
def away (P : RealSpec.Pointed.{u}) (hp : Good P) : Chart (Away P) P :=
  letI := hp.2
  ⟨Subtype.val,isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal,Subtype.range_coe⟩

variable {Z : Type u} [TopologicalSpace Z] {W : Type} [TopologicalSpace W]
lemma Chart.ne (c : Chart Z P) (x : Z) : c.f x ≠ P.base.point :=
  show c.f x ∈ ({P.base.point}ᶜ : Set P.base) from c.onto ▸ Set.mem_range_self x

def Chart.add (c : Chart Z P) (t : RealSpec.Action W) :
    Chart (Z × W) (smashSpace P (RealSpec.sphere t)) := by
  let T := RealSpec.sphere t
  let m : P.base × T.base → (smashSpace P T).base := fun p => pt P T p.1 p.2
  let i : Z × W → P.base × T.base := Prod.map c.f OnePoint.some
  have hi : IsOpenEmbedding i := c.emb.prodMap OnePoint.isOpenEmbedding_coe
  have hn (x : Z × W) (y : P.base × T.base) (h : m (i x) = m y) : i x = y := by
    exact (quot_sep (A := axes P T) (x := i x) (y := y) h).resolve_right
      (fun e => e.1.elim (c.ne x.1) (OnePoint.coe_ne_infty x.2))
  have hm : IsQuotientMap m := isQuotientMap_quot_mk
  refine ⟨m ∘ i, .of_continuous_injective_isOpenMap (hm.continuous.comp hi.continuous)
    (fun x y h => hi.injective (hn x (i y) h)) ?_,?_⟩
  · intro s hs
    apply hm.isOpen_preimage.mp
    have e : m ⁻¹' ((m ∘ i) '' s) = i '' s := by
      ext y
      constructor
      · rintro ⟨x,hx,he⟩
        exact ⟨x,hx,hn x y he⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x,hx,rfl⟩
    rw [e]
    exact hi.isOpenMap s hs
  · ext y
    constructor
    · rintro ⟨⟨x,w⟩,rfl⟩
      exact fun e => ((atPt P T (c.f x) (↑w : OnePoint W)).mp e).elim
        (c.ne x) (OnePoint.coe_ne_infty w)
    · revert y
      rintro ⟨x,w⟩ h
      have hh := mt (atPt P T x w).mpr h
      obtain ⟨x',rfl⟩ := show x ∈ Set.range c.f by
        rw [c.onto]
        exact fun e => hh (Or.inl e)
      change OnePoint W at w
      cases w using OnePoint.rec with
      | infty => exact (hh (Or.inr rfl)).elim
      | coe w => exact ⟨(x',w),rfl⟩

def Chart.homeo (c : Chart Z P) (hp : Good P) : OnePoint Z ≃ₜ P.base :=
  letI := hp.1
  letI := hp.2
  OnePoint.equivOfIsEmbeddingOfRangeEq P.base.point _ c.emb.toIsEmbedding c.onto

open BalancedSpec
abbrev Src (P : RealSpec.Pointed.{u}) := neg 4 (smashSpace P B)
abbrev Source (P : RealSpec.Pointed.{u}) := ((((Away P × V) × ℝ) × ℝ) × ℝ) × ℝ
abbrev Target (P : RealSpec.Pointed.{u}) := (((Away P × ℂ) × ℂ) × ℂ) × ℂ

def realChart (hp : Good P) : Chart (Source P) (Src P) :=
  (((((away P hp).add sign).add fixedLine).add fixedLine).add fixedLine).add fixedLine
def complexChart (hp : Good P) : Chart (Target P) (four P) :=
  ((((away P hp).add (RealSpec.Action.mk (X := ℂ) (starRingEnd ℂ) Complex.continuous_conj star_star)).add
    (RealSpec.Action.mk (X := ℂ) (starRingEnd ℂ) Complex.continuous_conj star_star)).add
    (RealSpec.Action.mk (X := ℂ) (starRingEnd ℂ) Complex.continuous_conj star_star)).add
    (RealSpec.Action.mk (X := ℂ) (starRingEnd ℂ) Complex.continuous_conj star_star)

def pack (P : RealSpec.Pointed.{u}) : Source P ≃ₜ Target P where
  toFun p :=
    let v := p.1.1.1.1.2
    ((((p.1.1.1.1.1,⟨p.1.1.1.2,v 0⟩),⟨p.1.1.2,v 1⟩),⟨p.1.2,v 2⟩),⟨p.2,v 3⟩)
  invFun p :=
    let v : V := WithLp.toLp 2 ![p.1.1.1.2.im,p.1.1.2.im,p.1.2.im,p.2.im]
    (((((p.1.1.1.1,v),p.1.1.1.2.re),p.1.1.2.re),p.1.2.re),p.2.re)
  left_inv p := by
    have he (v : V) : WithLp.toLp 2 ![v 0,v 1,v 2,v 3] = v := by
      ext j
      fin_cases j <;> rfl
    dsimp only
    rw [he]
  right_inv _ := rfl
  continuous_toFun := by
    have c (a b : Source P → ℝ) (ha : Continuous a) (hb : Continuous b) :
        Continuous (fun p => (⟨a p,b p⟩ : ℂ)) :=
      Complex.equivRealProdCLM.symm.continuous.comp (ha.prodMk hb)
    exact ((((continuous_fst.fst.fst.fst.fst.prodMk (c _ _ (by fun_prop) (by fun_prop))).prodMk
      (c _ _ (by fun_prop) (by fun_prop))).prodMk (c _ _ (by fun_prop) (by fun_prop))).prodMk
      (c _ _ (by fun_prop) (by fun_prop)))
  continuous_invFun := by
    have hv : Continuous (fun p : Target P =>
        (WithLp.toLp 2 ![p.1.1.1.2.im,p.1.1.2.im,p.1.2.im,p.2.im] : V)) := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
    exact (((((continuous_fst.fst.fst.fst.prodMk hv).prodMk (by fun_prop)).prodMk
      (by fun_prop)).prodMk (by fun_prop)).prodMk (by fun_prop))

lemma goodBalanced : Good balancedSphere :=
  ⟨inferInstanceAs (CompactSpace S),inferInstanceAs (T2Space S)⟩

lemma goodFour (hp : Good P) : Good (four P) := repGood goodBalanced 4 hp
lemma goodSrc (hp : Good P) : Good (Src P) := repGood (lineGood fixedLine) 4 (goodSmash hp goodB)

def shuffle (hp : Good P) : (Src P).base ≃ₜ (four P).base :=
  ((realChart hp).homeo (goodSrc hp)).symm.trans
    ((pack P).onePointCongr.trans ((complexChart hp).homeo (goodFour hp)))

lemma shuffle_hit (hp : Good P) (p : Source P) :
    shuffle hp ((realChart hp).f p) = (complexChart hp).f (pack P p) :=
  congrArg ((pack P).onePointCongr.trans ((complexChart hp).homeo (goodFour hp)))
    (((realChart hp).homeo (goodSrc hp)).symm_apply_apply (↑p : OnePoint (Source P)))

lemma shuffle_pt (hp : Good P) : shuffle hp (Src P).base.point = (four P).base.point :=
  congrArg ((pack P).onePointCongr.trans ((complexChart hp).homeo (goodFour hp)))
    (((realChart hp).homeo (goodSrc hp)).symm_apply_apply ∞)

lemma chart_cases {Z : Type u} [TopologicalSpace Z] (c : Chart Z P) (x : P.base) :
    x = P.base.point ∨ ∃ a, c.f a = x := by
  by_cases h : x = P.base.point
  · exact Or.inl h
  · right
    change x ∈ Set.range c.f
    rw [c.onto]
    exact h

def interleave (hp : Good P) : Arrow (Src P) (four P) where
  f := ⟨shuffle hp,(shuffle hp).continuous⟩
  pt := shuffle_pt hp
  eqv x := by
    change shuffle hp _ = (four P).action.act (shuffle hp x)
    rcases chart_cases (realChart hp) x with rfl | ⟨⟨⟨⟨⟨⟨x,v⟩,a⟩,b⟩,c⟩,d⟩,rfl⟩
    · rw [(Src P).fixed,shuffle_pt,(four P).fixed]
    · let y : Away P := ⟨P.action.act x.val, fun h =>
        x.property (P.action.square.injective (h.trans P.fixed.symm))⟩
      rw [shuffle_hit]
      exact shuffle_hit hp (((((y,-v),a),b),c),d)

lemma mk_base (P : RealSpec.Pointed.{u}) (T : RealSpec.Pointed.{0}) (z : T.base) :
    pt P T P.base.point z = (smashSpace P T).base.point :=
  (atPt _ _ _ _).mpr (Or.inl rfl)

lemma tuple_base (P : RealSpec.Pointed.{u}) (z : Fin 4 → ℂ) :
    tuple P P.base.point z = (four P).base.point := by
  unfold tuple
  erw [mk_base,mk_base,mk_base,mk_base]

lemma fixed_base (P : RealSpec.Pointed.{u}) (z : V) :
    fixedTuple P P.base.point z = (neg 4 P).base.point := by
  unfold fixedTuple
  rw [(smash_zero _ _).2 (Or.inl rfl),(smash_zero _ _).2 (Or.inl rfl),
    (smash_zero _ _).2 (Or.inl rfl),(smash_zero _ _).2 (Or.inl rfl)]
  rfl

lemma interleave_val (hp : Good P) (x : P.base) (v t : V) :
    (interleave hp).f (fixedTuple _ (pt P B x (↑v : OnePoint V)) t) =
      tuple P x (fun i => t i + (v i : ℂ) * Complex.I) := by
  by_cases hx : x = P.base.point
  · subst x
    erw [mk_base,fixed_base,(interleave hp).pt,tuple_base]
  · have h : (fun i => t i + (v i : ℂ) * Complex.I) = (fun i => (⟨t i,v i⟩ : ℂ)) :=
      funext fun i => Complex.re_add_im ⟨t i,v i⟩
    rw [h]
    exact shuffle_hit hp ((((((⟨x,hx⟩ : Away P),v),t 0),t 1),t 2),t 3)

def fixIn (P : RealSpec.Pointed.{u}) := tensorRight P line

def restrictFour (P : RealSpec.Pointed.{u}) : Arrow (neg 4 P) (four P) :=
  comp (extend balancedSphere (extend balancedSphere (extend balancedSphere (fixIn P))))
    (comp (extend balancedSphere (extend balancedSphere (fixIn (susp P))))
      (comp (extend balancedSphere (fixIn (neg 2 P))) (fixIn (neg 3 P))))

lemma fixed_cases (x : (neg 4 P).base) : x = (neg 4 P).base.point ∨
    ∃ y t, fixedTuple P y t = x := by
  rcases x with ⟨⟨⟨⟨y,a⟩,b⟩,c⟩,d⟩
  change OnePoint ℝ at a b c d
  change smashPt _ (smashPt _ (smashPt _ (smashPt P y a) b) c) d =
    (susp (susp (susp (susp P)))).base.point ∨ _
  rw [smash_zero,smash_zero,smash_zero,smash_zero]
  cases d using OnePoint.rec with
  | infty => exact .inl (.inr rfl)
  | coe d =>
    cases c using OnePoint.rec with
    | infty => exact .inl (.inl (.inr rfl))
    | coe c =>
      cases b using OnePoint.rec with
      | infty => exact .inl (.inl (.inl (.inr rfl)))
      | coe b =>
        cases a using OnePoint.rec with
        | infty => exact .inl (.inl (.inl (.inl (.inr rfl))))
        | coe a => exact .inr ⟨y,WithLp.toLp 2 ![a,b,c,d],rfl⟩

lemma restricted_val (P : RealSpec.Pointed.{u}) (x : P.base) (t : V) :
    (restrictFour P).f (fixedTuple P x t) = tuple P x (fun i => t i) := rfl

lemma origin_factor (hp : Good P) (x : (neg 4 P).base) :
    (interleave hp).f ((lifts F 4 (origin P)).f x) = (restrictFour P).f x := by
  rcases fixed_cases x with rfl | ⟨y,t,rfl⟩
  · exact (congrArg (interleave hp).f (lifts F 4 (origin P)).pt).trans
      ((interleave hp).pt.trans (restrictFour P).pt.symm)
  · exact (interleave_val hp y 0 t).trans
      ((congrArg (tuple P y) (by funext i; simp)).trans (restricted_val P y t).symm)

open IndexGeometry.TOP05.Balanced (res val_res)
def β (hp : Good P) := (canonical P hp).choose

lemma β_step (hp : Good P) : BottStep P (β hp) := by
  obtain ⟨c,t⟩ := hp
  exact ⟨pullKR (collapseSphere P),RealPencil.exterior P.action,pulls _,
    fun E L => ⟨_,Balanced.tensor_model E L,RealPencil.exterior_of E L⟩,
    Balanced.pull_inj P,(canonical P ⟨c,t⟩).choose_spec⟩

lemma gb (hp : Good P) : Good (smash P) := goodSmash hp goodBalanced
def β4 (hp : Good P) :=
  ((β hp).trans (β (gb hp))).trans ((β (gb (gb hp))).trans (β (gb (gb (gb hp)))))

lemma fourth_of_restriction (h : ∀ (X : RealSpec.Pointed.{u}) (hx : Good X),
    ∀ z, pullKR (restrictFour X).toMap (β4 hx z).val = 0) : fourthType.{u} := by
  intro X hx
  have := (goodFour hx).1
  have := (goodFour hx).2
  have := (goodSrc hx).1
  have := (goodSrc hx).2
  obtain ⟨cn,tn⟩ := repGood (lineGood fixedLine) 4 hx
  let k := interleave hx
  let r := AddEquiv.ofBijective (res k) (res_bijective k (shuffle hx).bijective)
  let i : Arrow (neg 4 X) (Src X) := lifts F 4 (origin X)
  refine ⟨_,_,_,_,k,restrictFour X,r,res (restrictFour X),res i,β_step hx,β_step (gb hx),
    β_step (gb (gb hx)),β_step (gb (gb (gb hx))),interleave_val hx,restricted_val X,
    (induces k).choose_spec,(induces _).choose_spec,(induces i).choose_spec,?_⟩
  intro z
  refine ⟨Balanced.res_comp i k (restrictFour X) (origin_factor hx) (β4 hx z),Subtype.ext ?_⟩
  exact (val_res (restrictFour X) (β4 hx z)).trans (h X hx z)

def back (hq : Good Q) (i : Arrow P Q) : reduced Q →+ reduced P := pullAt 0 hq i

lemma back_spec (hq : Good Q) (i : Arrow P Q) : Induces i (back hq i) := pullAt_spec 0 hq i
lemma back_val (hp : Good P) (hq : Good Q) (i : Arrow P Q) (z : reduced Q) :
    (back hq i z).val = pullKR i.toMap z.val := by
  obtain ⟨cp,tp⟩ := hp
  obtain ⟨cq,tq⟩ := hq
  exact induced_val (back_spec ⟨cq,tq⟩ i) z

variable {R : RealSpec.Pointed.{u}}
lemma back_comp (hp : Good P) (hq : Good Q) (hr : Good R)
    (i : Arrow P Q) (j : Arrow Q R) (z : reduced R) :
    back hr (comp j i) z = back hq i (back hr j z) :=
  (pullAt_comp 0 hp hq hr i j (comp j i) (fun _ => rfl) z).symm

lemma gs (hp : Good P) : Good (susp P) := goodSmash hp (lineGood _)
lemma gf : Good F := lineGood _

def eta (hp : Good P) : reduced P →+ reduced (susp P) :=
  (back (gb hp) (fixIn P)).comp (β hp).toAddMonoidHom

lemma beta_nat (hp : Good P) (hq : Good Q) (i : Arrow P Q) (z : reduced Q) :
    back (gb hq) (extend balancedSphere i) (β hq z) = β hp (back hq i z) :=
  (canonical_nat hp hq i _ _ (back_spec _ _) (back_spec _ _) z).symm

lemma eta_nat (hp : Good P) (hq : Good Q) (i : Arrow P Q) (z : reduced Q) :
    back (gs hq) (extend F i) (eta hq z) = eta hp (back hq i z) := by
  change back (gs hq) (extend F i) (back (gb hq) (fixIn Q) (β hq z)) =
    back (gb hp) (fixIn P) (β hp (back hq i z))
  rw [← beta_nat hp hq i,← back_comp (gs hp),← back_comp (gs hp)]
  have e : comp (fixIn Q) (extend F i) = comp (extend balancedSphere i) (fixIn P) := by
    have hh : (comp (fixIn Q) (extend F i)).toMap =
        (comp (extend balancedSphere i) (fixIn P)).toMap := map_eq (by rintro ⟨x,z⟩; rfl)
    exact (show ∀ a b : Arrow (susp P) (smash Q), a.toMap = b.toMap → a = b from by
      rintro ⟨a,ha⟩ ⟨b,hb⟩ e; cases e; rfl) _ _ hh
  rw [e]

def powers : (n : ℕ) → {P : RealSpec.Pointed.{u}} → (hp : Good P) →
    reduced P →+ reduced (neg n P)
  | 0, _, _ => AddMonoidHom.id _
  | n+1, _, hp => (powers n (gs hp)).comp (eta hp)

lemma powers_nat (n : ℕ) (hp : Good P) (hq : Good Q) (i : Arrow P Q) (z : reduced Q) :
    back (repGood gf n hq) (lifts F n i) (powers n hq z) = powers n hp (back hq i z) := by
  induction n generalizing P Q with
  | zero => rfl
  | succ n ih =>
    exact (ih (gs hp) (gs hq) (extend F i) (eta hq z)).trans
      (congrArg (powers n (gs hp)) (eta_nat hp hq i z))

lemma powers_four (hp : Good P) (z : reduced P) :
    pullKR (restrictFour P).toMap (β4 hp z).val = (powers 4 hp z).val := by
  rw [← back_val (repGood gf 4 hp) (goodFour hp)]
  apply congrArg Subtype.val
  change back (goodFour hp) (restrictFour P)
    (β (gb (gb (gb hp))) (β (gb (gb hp)) (β (gb hp) (β hp z)))) = _
  unfold restrictFour
  erw [back_comp (repGood gf 4 hp) (gb (gb (gb (gs hp)))),
    beta_nat (gb (gb (gs hp))) (gb (gb (gb hp))),beta_nat (gb (gs hp)) (gb (gb hp)),
    beta_nat (gs hp) (gb hp), back_comp (repGood gf 4 hp) (gb (gb (gs (gs hp)))),
    beta_nat (gb (gs (gs hp))) (gb (gb (gs hp))),beta_nat (gs (gs hp)) (gb (gs hp)),
    back_comp (repGood gf 4 hp) (gb (gs (gs (gs hp)))),
    beta_nat (gs (gs (gs hp))) (gb (gs (gs hp)))]
  rfl

section Coeff
open ClassicalGroups JointTopology.Bundles.Clutch
abbrev S4 := neg 3 F
lemma good4 : Good S4 := repGood gf 3 gf
def coefficientChart : Chart (((ℝ × ℝ) × ℝ) × ℝ) S4 :=
  let c : Chart ℝ F := ⟨OnePoint.some,OnePoint.isOpenEmbedding_coe,OnePoint.compl_infty.symm⟩
  ((c.add fixedLine).add fixedLine).add fixedLine

def trivialSphere (a : Rim 4) : RealSpec.Pointed.{0} :=
  ⟨based (Sphere 4) a.val,fixed _,rfl⟩

lemma sphere_compare (a : Rim 4) :
    ∃ f : Arrow S4 (trivialSphere a), Function.Bijective f.f := by
  have hd : Module.finrank ℝ (SixPlane.Ambient 4) = Module.finrank ℝ (Horizontal 4) + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (Horizontal 4 × ℝ)).finrank_eq]
    simp
  obtain ⟨e,he⟩ := SixPlane.onePointModel 4 (SixPlane.standard 4 a.val) hd
  let w : (((ℝ × ℝ) × ℝ) × ℝ) ≃ₜ Horizontal 4 :=
    (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
      (𝕜 := ℝ) (by simp)).some.toHomeomorph
  let u := (coefficientChart.homeo good4).symm.trans
    (w.onePointCongr.trans (e.trans (SixPlane.standard 4).symm))
  refine ⟨⟨⟨⟨u,u.continuous⟩,?_⟩,?_⟩,u.bijective⟩
  · intro x
    have hx : S4.action.act x = x := by
      rcases chart_cases coefficientChart x with rfl | ⟨a,rfl⟩
      · exact S4.fixed
      · rfl
    rw [hx]
    rfl
  · have h : (coefficientChart.homeo good4).symm S4.base.point = ∞ :=
      (coefficientChart.homeo good4).symm_apply_apply ∞
    change (SixPlane.standard 4).symm (e (w.onePointCongr
      ((coefficientChart.homeo good4).symm S4.base.point))) = a.val
    rw [h,show w.onePointCongr ∞ = ∞ from rfl,he,Homeomorph.symm_apply_apply]

lemma coeff_torsion (x : reduced S4) (hx : x+x = 0) : x = 0 := by
  let a : Rim 4 := ⟨⟨(EuclideanSpace.single 0 1,0),by simp⟩,rfl⟩
  let : CompactSpace (Sphere 4) := sphereCompact 4
  let : CompactSpace (trivialSphere a).base := sphereCompact 4
  let : T2Space (trivialSphere a).base := inferInstanceAs (T2Space (Sphere 4))
  have := good4.1
  have := good4.2
  obtain ⟨f,hf⟩ := sphere_compare a
  obtain ⟨hin,hs⟩ := res_bijective f hf
  obtain ⟨y,rfl⟩ := hs x
  have hy : y + y = 0 := hin (by rw [map_add,hx,map_zero])
  obtain ⟨c,_,hc,_⟩ := (fixedCore (X := Sphere 4)).2.2.2
  obtain ⟨z,hz⟩ := c.surjective y.val
  have hh : z ∈ (BundleKSpec.rankAt ℝ a.val).ker := by
    rw [AddMonoidHom.mem_ker,← hc,hz]
    exact y.property
  let w : red ℝ a := ⟨z,(BundleK.evaluation_zero_iff a.val z).mpr hh⟩
  have hw : w+w = 0 := by
    apply Subtype.ext
    change z + z = 0
    apply c.injective
    rw [map_add,hz,map_zero]
    exact congrArg Subtype.val hy
  have hz0 : z = 0 := congrArg Subtype.val (torsion a w hw)
  have hy0 : y = 0 := Subtype.ext (hz.symm.trans ((congrArg c hz0).trans (map_zero _)))
  rw [hy0,map_zero]

def mu := back goodBalanced line b

lemma mu_double : mu + mu = 0 := by
  obtain ⟨x,⟨i,r,hi,hr,rfl⟩,hx⟩ := mobius
  have he : i = line := by
    have hm : i.toMap = line.toMap := by
      apply map_eq
      intro y
      change OnePoint ℝ at y
      cases y using OnePoint.rec with
      | infty => exact i.pt
      | coe y => exact hi y
    exact (show ∀ a b : Arrow F balancedSphere, a.toMap = b.toMap → a = b from by
      rintro ⟨a,ha⟩ ⟨b,hb⟩ h; cases h; rfl) _ _ hm
  subst i
  rw [unique_pull goodBalanced hr (back_spec goodBalanced line)] at hx
  exact hx

lemma mu_four : powers 3 gf mu = 0 :=
  coeff_torsion _ (by rw [← map_add,mu_double,map_zero])
end Coeff

section Cart
variable (P : RealSpec.Pointed.{u}) (T : RealSpec.Pointed.{0})
def cart : RealSpec.Pointed.{u} :=
  ⟨based (P.base × T.base) (P.base.point,T.base.point),
    ⟨Prod.map P.action.act T.action.act,P.action.cont.prodMap T.action.cont,
      fun x => Prod.ext (P.action.square x.1) (T.action.square x.2)⟩,
    Prod.ext P.fixed T.fixed⟩

def dropAxes : Arrow (cart P T) (smashSpace P T) :=
  ⟨⟨⟨Quot.mk _,continuous_quot_mk⟩,fun _ => rfl⟩,rfl⟩

def axis : RealSpec.Pointed.{u} :=
  let inv : Set.MapsTo (cart P T).action.act (axes P T) (axes P T) :=
    fun _ h => Or.imp (fun e => (congrArg P.action.act e).trans P.fixed)
      (fun e => (congrArg T.action.act e).trans T.fixed) h
  ⟨based (axes P T) ⟨(P.base.point,T.base.point),Or.inl rfl⟩,
    ⟨_,((cart P T).action.cont.comp continuous_subtype_val).subtype_mk
      (fun x => inv x.property),fun x => Subtype.ext ((cart P T).action.square x.val)⟩,
    Subtype.ext (cart P T).fixed⟩

def upSpace : RealSpec.Pointed.{u} :=
  ⟨based (ULift.{u} T.base) (ULift.up T.base.point),
    ⟨fun x => ULift.up (T.action.act x.down),continuous_uliftUp.comp
      (T.action.cont.comp continuous_uliftDown),fun x => congrArg ULift.up (T.action.square x.down)⟩,
    congrArg ULift.up T.fixed⟩

def axisInc : Arrow (axis P T) (cart P T) :=
  ⟨⟨⟨Subtype.val,continuous_subtype_val⟩,fun _ => rfl⟩,rfl⟩

def vertical : Arrow (upSpace T) (axis P T) :=
  ⟨⟨⟨fun z => ⟨(P.base.point,z.down),Or.inl rfl⟩,
    (continuous_const.prodMk continuous_uliftDown).subtype_mk _⟩,
    fun _ => Subtype.ext (Prod.ext P.fixed.symm rfl)⟩,rfl⟩

def pr₁ : Arrow (cart P T) P := ⟨⟨ContinuousMap.fst,fun _ => rfl⟩,rfl⟩
def pr₂ : Arrow (cart P T) (upSpace T) :=
  ⟨⟨⟨fun x => ULift.up x.2,continuous_uliftUp.comp continuous_snd⟩,fun _ => rfl⟩,rfl⟩

lemma vertical_cof : Cofiber (vertical P T) (comp (pr₁ P T) (axisInc P T)) where
  inj := fun _ _ e => congrArg (fun p : axes P T => ULift.up p.val.2) e
  onto := fun x => ⟨⟨(x,T.base.point),Or.inr rfl⟩,rfl⟩
  fiber := by
    intro p
    constructor
    · intro h
      exact ⟨ULift.up p.val.2,Subtype.ext (Prod.ext h.symm rfl)⟩
    · rintro ⟨z,rfl⟩
      rfl
  sep := by
    intro x y e
    change x.val.1 = y.val.1 at e
    rcases x.property with h|h
    · exact Or.inr h
    rcases y.property with k|k
    · exact Or.inr (e.trans k)
    exact Or.inl (Subtype.ext (Prod.ext e (h.trans k.symm)))

lemma drop_cof : Cofiber (axisInc P T) (dropAxes P T) where
  inj := Subtype.val_injective
  onto := by rintro ⟨p⟩; exact ⟨p,rfl⟩
  fiber := by
    rintro ⟨x,z⟩
    exact (atPt P T x z).trans ⟨fun h => ⟨⟨_,h⟩,rfl⟩,by rintro ⟨p,h⟩; exact (show (x,z) ∈ axes P T from Eq.mp (congrArg (· ∈ axes P T) h) p.property)⟩
  sep := fun x y h => (quot_sep (A := axes P T) (x := x) (y := y) h).imp_right
    (fun a => (atPt _ _ _ _).2 a.1)
end Cart

variable {T : RealSpec.Pointed.{0}}

lemma cartGood (hp : Good P) (ht : Good T) : Good (cart P T) := by
  obtain ⟨cp,tp⟩ := hp
  obtain ⟨ct,tt⟩ := ht
  exact ⟨inferInstanceAs (CompactSpace (P.base × T.base)),inferInstanceAs (T2Space (P.base × T.base))⟩

lemma split_drop {X Y Z D E : RealSpec.Pointed.{u}} (hx : Good X) (hy : Good Y) (hz : Good Z)
    (hd : Good D) (he : Good E) (j : Arrow X Y) (q : Arrow Y Z) (i : Arrow Y D)
    (r : Arrow D X) (f : Arrow D Z) (c : Arrow D E)
    (h : Cofiber j q) (hc : Cofiber i c)
    (hr : ∀ x, r.f (i.f (j.f x)) = x) (hf : ∀ x, f.f (i.f x) = q.f x) (n : ℕ) :
    Function.Injective (back (repGood gf n he) (lifts F n c)) := by
  induction n generalizing X Y Z D E with
  | zero =>
    obtain ⟨cx,tx⟩ := hx
    obtain ⟨cy,ty⟩ := hy
    obtain ⟨cz,tz⟩ := hz
    obtain ⟨cd,td⟩ := hd
    obtain ⟨ce,te⟩ := he
    exact Balanced.smash_inj j q i r f c h hc hr hf
  | succ n ih =>
    refine ih (gs hx) (gs hy) (gs hz) (gs hd) (gs he) (extend F j) (extend F q)
      (extend F i) (extend F r) (extend F f) (extend F c)
      (extendCofiber h F) (extendCofiber hc F) ?_ ?_
    · rintro ⟨x,z⟩
      exact congrArg (fun y => pt X F y z) (hr x)
    · rintro ⟨x,z⟩
      exact congrArg (fun y => pt Z F y z) (hf x)

lemma drop_inj (hp : Good P) (ht : Good T) (n : ℕ) :
    Function.Injective (back (repGood gf n (goodSmash hp ht)) (lifts F n (dropAxes P T))) := by
  have := hp.1
  have := hp.2
  have := ht.1
  have := ht.2
  have ax : IsClosed (axes P T) := (isClosed_singleton.preimage continuous_fst).union
    (isClosed_singleton.preimage continuous_snd)
  have hu : Good (upSpace.{u} T) :=
    ⟨inferInstanceAs (CompactSpace (ULift.{u} T.base)),inferInstanceAs (T2Space (ULift.{u} T.base))⟩
  have ha : Good (axis P T) :=
    ⟨isCompact_iff_compactSpace.mp ax.isCompact,inferInstanceAs (T2Space (axes P T))⟩
  exact split_drop hu ha hp (cartGood hp ht) (goodSmash hp ht) _ _ _ (pr₂ P T) (pr₁ P T) _
    (vertical_cof P T) (drop_cof P T) (fun _ => rfl) (fun _ => rfl) n

open RealPencil RealPencilSpec
variable {U : RealSpec.Pointed.{0}}
def crossRight (P : RealSpec.Pointed.{u}) (j : Arrow T U) : Arrow (cart P T) (cart P U) :=
  ⟨⟨⟨Prod.map id j.f,continuous_id.prodMap j.f.continuous⟩,
    fun p => Prod.ext rfl (j.eqv p.2)⟩,Prod.ext rfl j.pt⟩

def crossLeft (T : RealSpec.Pointed.{0}) (j : Arrow P Q) : Arrow (cart P T) (cart Q T) :=
  ⟨⟨⟨Prod.map j.f id,j.f.continuous.prodMap continuous_id⟩,
    fun p => Prod.ext (j.eqv p.1) rfl⟩,Prod.ext j.pt rfl⟩

def step (P : RealSpec.Pointed.{u}) : KR0 P.action →+ KR0 (cart P F).action :=
  (pullKR (crossRight P line).toMap).comp ((exterior P.action).flip b.val)

lemma step_val (P : RealSpec.Pointed.{u}) (z : KR0 P.action) :
    step P z = pullKR (crossRight P line).toMap (exterior P.action z b.val) := rfl

lemma step_nat (hq : Good Q) (i : Arrow P Q) (z : KR0 Q.action) :
    step P (pullKR i.toMap z) = pullKR (crossLeft F i).toMap (step Q z) := by
  have := hq.1
  have := hq.2
  obtain ⟨cc,tc⟩ := cartGood hq goodBalanced
  let f := Descent.compose (crossRight Q line).toMap (crossLeft F i).toMap
  rw [step_val,step_val,← exterior_natural]
  exact (pull_comp (crossRight P line).toMap (crossLeft balancedSphere i).toMap f (fun _ => rfl)
    (exterior Q.action z b.val)).trans (pull_comp (crossLeft F i).toMap
      (crossRight Q line).toMap f (fun _ => rfl) _).symm

lemma step_eta (hp : Good P) (z : reduced P) :
    (back (gs hp) (dropAxes P F) (eta hp z)).val = step P z.val := by
  have := hp.1
  have := hp.2
  let f := Descent.compose (collapseSphere P) (crossRight P line).toMap
  rw [back_val (cartGood hp gf)]
  change pullKR _ (back (gb hp) (fixIn P) (β hp z)).val = _
  rw [back_val (gs hp),pull_comp _ _ f (fun _ => rfl),
    ← pull_comp (crossRight P line).toMap (collapseSphere P) f (fun _ => rfl)]
  exact congrArg (pullKR (crossRight P line).toMap) ((canonical P hp).choose_spec z)

abbrev tower (n : ℕ) (P : RealSpec.Pointed.{u}) := (fun X => cart X F)^[n] P

def steps : (n : ℕ) → (P : RealSpec.Pointed.{u}) → KR0 P.action →+ KR0 (tower n P).action
  | 0, _ => AddMonoidHom.id _
  | n+1, P => (steps n (cart P F)).comp (step P)

lemma detects (n : ℕ) (hp : Good P) (z : reduced P) :
    powers n hp z = 0 ↔ steps n P z.val = 0 := by
  induction n generalizing P with
  | zero => exact ⟨fun h => congrArg Subtype.val (show z = 0 from h),fun h => Subtype.ext h⟩
  | succ n ih =>
    have inj := drop_inj hp gf n
    change powers n (gs hp) (eta hp z) = 0 ↔ steps n (cart P F) (step P z.val) = 0
    rw [← inj.eq_iff,map_zero,powers_nat n (i := dropAxes P F) (cartGood hp gf) (gs hp)]
    exact (ih (cartGood hp gf) _).trans (by rw [step_eta])

lemma steps_nat (n : ℕ) (hq : Good Q) (i : Arrow P Q) :
    ∃ j : Arrow (tower n P) (tower n Q), ∀ z,
      steps n P (pullKR i.toMap z) = pullKR j.toMap (steps n Q z) := by
  induction n generalizing P Q with
  | zero => exact ⟨i,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨j,hj⟩ := ih (cartGood hq gf) (crossLeft F i)
    refine ⟨j,fun z => ?_⟩
    change steps n (cart P F) (step P (pullKR i.toMap z)) =
      pullKR j.toMap (steps n (cart Q F) (step Q z))
    rw [step_nat hq,hj]

section Cross
open Products
open scoped TensorProduct

def secondBundle (P : RealSpec.Pointed.{u}) (G : RealBundle T.action) :
    RealBundle (cart P T).action where
  F p := G.F p.2
  U i := Prod.snd ⁻¹' G.U i.2
  isOpen i := (G.isOpen i.2).preimage continuous_snd
  mem i := G.mem i.2
  put i p := G.put i.2 p.2
  get i p := G.get i.2 p.2
  left i p := G.left i.2 p.2
  right i p := G.right i.2 p.2
  changeChart i j v := (G.changeChart i.2 j.2 v).comp continuous_snd.continuousOn (fun _ h => h)
  lift p := G.lift p.2
  square p v := G.square p.2 v
  continuous i j v := (G.continuous i.2 j.2 v).comp continuous_snd.continuousOn (fun _ h => h)

def graph (P : RealSpec.Pointed.{u}) (T : RealSpec.Pointed.{0}) :
    Map (cart P T).action (times P.action (cart P T).action) :=
  ⟨⟨fun p => (p.1,p),continuous_fst.prodMk continuous_id⟩,fun _ => rfl⟩

def cross (E : RealBundle P.action) (G : RealBundle T.action) :
    RealBundle (cart P T).action :=
  pull (external E (secondBundle P G)) (graph P T)

def secondIso (P : RealSpec.Pointed.{u}) {G H : RealBundle T.action} (e : Iso G H) :
    Iso (secondBundle P G) (secondBundle P H) where
  e p := e.e p.2
  intertwine p := e.intertwine p.2
  continuous i j v := (e.continuous i.2 j.2 v).comp continuous_snd.continuousOn (fun _ h => h)
  inverse i j v := (e.inverse i.2 j.2 v).comp continuous_snd.continuousOn (fun _ h => h)

def multiply (E : RealBundle P.action) (T : RealSpec.Pointed.{0}) :
    KR0 T.action →+ KR0 (cart P T).action :=
  liftKR (fun G => ofBundle _ (cross E G))
    (fun e => of_iso (pullIso (isoOfBijective (tensorMap (Ops.ident E)
      (Ops.ofIso (secondIso P e))) (fun p =>
        (TensorProduct.congr (LinearEquiv.refl ℂ (E.F p.1)) (e.e p.2.2)).bijective)) (graph P T)))
    (fun G H => (of_iso (pullIso (distR E (secondBundle P G) (secondBundle P H))
      (graph P T))).trans ((of_iso (pullSum _ _ (graph P T))).trans (of_sum _ _)))

lemma multiply_of (E : RealBundle P.action) (G : RealBundle T.action) :
    multiply E T (ofBundle _ G) = ofBundle _ (cross E G) :=
  FreeAbelianGroup.lift_apply_of (fun L => ofBundle _ (cross E L)) G

lemma cross_cast (E : RealBundle P.action) (G : RealBundle U.action)
    (x : P.base) (y z : U.base) (h : z = U.action.act y)
    (v : E.F x ⊗[ℂ] G.F y) :
    ((Prod.ext (rfl : P.action.act x = P.action.act x) h :
      (P.action.act x,z) = (P.action.act x,U.action.act y)).symm ▸
      TensorProduct.map (E.lift x) (G.lift y) :
        (E.F x ⊗[ℂ] G.F y) →ₛₗ[starRingEnd ℂ]
          (E.F (P.action.act x,z).1 ⊗[ℂ] G.F (P.action.act x,z).2)) v =
    TensorProduct.map (E.lift x) ((h.symm ▸ G.lift y) : G.F y →ₛₗ[starRingEnd ℂ] G.F z) v := by
  subst z
  rfl

def cross_pull (E : RealBundle P.action) (G : RealBundle U.action) (i : Arrow T U) :
    Iso (pull (cross E G) (crossRight P i).toMap) (cross E (pull G i.toMap)) :=
  { e := fun _ => LinearEquiv.refl _ _
    intertwine := fun p v => cross_cast E G p.1 (i.f p.2) _ (i.eqv p.2) v
    continuous := (cross E (pull G i.toMap)).changeChart
    inverse := (cross E (pull G i.toMap)).changeChart }

lemma step_of (E : RealBundle P.action) :
    step P (ofBundle _ E) = multiply E F mu.val := by
  have hm : mu.val = pullKR line.toMap b.val := back_val gf goodBalanced line b
  rw [step_val,hm]
  have hh (G : RealBundle balancedSphere.action) :
      pullKR (crossRight P line).toMap (exterior P.action (ofBundle _ E) (ofBundle _ G)) =
        multiply E F (pullKR line.toMap (ofBundle _ G)) := by
    rw [exterior_of,pulls,multiply_of]
    change pullKR (crossRight P line).toMap (ofBundle _ (cross E G)) = _
    rw [pulls]
    exact of_iso (cross_pull E G line)
  change pullKR _ (exterior _ _ (ofBundle _ H - ofBundle _ (one _))) =
    multiply E F (pullKR _ (ofBundle _ H - ofBundle _ (one _)))
  rw [map_sub,map_sub,map_sub,map_sub]
  exact congrArg₂ (· - ·) (hh H) (hh (one _))

def associate (P : RealSpec.Pointed.{u}) (T U : RealSpec.Pointed.{0}) :
    Arrow (cart (cart P T) U) (cart P (cart T U)) :=
  ⟨⟨⟨fun x => (x.1.1,x.1.2,x.2),continuous_fst.fst.prodMk
    (continuous_fst.snd.prodMk continuous_snd)⟩,fun _ => rfl⟩,rfl⟩

lemma assoc_semilinear {A B C D J K : Model}
    (f : A →ₛₗ[starRingEnd ℂ] D) (g : B →ₛₗ[starRingEnd ℂ] J) (h : C →ₛₗ[starRingEnd ℂ] K)
    (x : (A ⊗[ℂ] B) ⊗[ℂ] C) :
    TensorProduct.assoc ℂ D J K (TensorProduct.map (TensorProduct.map f g) h x) =
      TensorProduct.map f (TensorProduct.map g h) (TensorProduct.assoc ℂ A B C x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ a b => rw [map_add,map_add,map_add,map_add,a,b]
  | tmul a c =>
    induction a using TensorProduct.inductionOn with
    | add _ _ a b => rw [TensorProduct.add_tmul,map_add,map_add,map_add,map_add,a,b]
    | tmul a b => simp only [TensorProduct.map_tmul,TensorProduct.assoc_tmul]

def assoc_iso (E : RealBundle P.action) (G : RealBundle T.action) (J : RealBundle U.action) :
    Iso (cross (cross E G) J) (pull (cross E (cross G J)) (associate P T U).toMap) := by
  let D := cross (cross E G) J
  let Z := pull (cross E (cross G J)) (associate P T U).toMap
  let e : ∀ x, D.F x ≃ₗ[ℂ] Z.F x := fun x =>
    TensorProduct.assoc ℂ (E.F x.1.1) (G.F x.1.2) (J.F x.2)
  refine isoOfBijective ⟨fun x => (e x).toLinearMap,?_,?_⟩ (fun x => (e x).bijective)
  · intro x v
    exact assoc_semilinear (E.lift x.1.1) (G.lift x.1.2) (J.lift x.2) v
  · intro i j v
    have hc := (e j).toLinearMap.continuous_of_finiteDimensional.comp_continuousOn
      (D.changeChart i j v)
    apply (hc.mono (show D.U i ∩ Z.U j ⊆ D.U i ∩ D.U j from
      fun _ h => ⟨h.1,⟨h.2.1,h.2.2.1⟩,h.2.2.2⟩)).congr
    intro x _
    exact TensorProduct.map_map_assoc (E.get j.1.1 x.1.1) (G.get j.1.2 x.1.2)
      (J.get j.2 x.2) (D.put i x v)

lemma step_assoc (E : RealBundle P.action) (T : RealSpec.Pointed.{0}) (z : KR0 T.action) :
    step (cart P T) (multiply E T z) =
      pullKR (associate P T F).toMap (multiply E (cart T F) (step T z)) := by
  refine onGenerators ((step (cart P T)).comp (multiply E T))
    ((pullKR (associate P T F).toMap).comp ((multiply E (cart T F)).comp (step T))) ?_ z
  intro G
  simp only [AddMonoidHom.comp_apply,multiply_of,step_of]
  have h (w : KR0 F.action) :
      multiply (cross E G) F w =
        pullKR (associate P T F).toMap (multiply E (cart T F) (multiply G F w)) := by
    refine onGenerators (multiply (cross E G) F)
      ((pullKR (associate P T F).toMap).comp ((multiply E (cart T F)).comp (multiply G F))) ?_ w
    intro J
    simp only [AddMonoidHom.comp_apply,multiply_of]
    exact of_iso (assoc_iso E G J)
  exact h mu.val

lemma steps_vanish (E : RealBundle P.action) (n : ℕ) (hp : Good P)
    (ht : Good T) (z : KR0 T.action) (h : steps n T z = 0) :
    steps n (cart P T) (multiply E T z) = 0 := by
  induction n generalizing T with
  | zero =>
    change z = 0 at h
    subst z
    exact map_zero _
  | succ n ih =>
    change steps n (cart (cart P T) F) (step (cart P T) (multiply E T z)) = 0
    rw [step_assoc]
    obtain ⟨j,hj⟩ := steps_nat n (cartGood hp (cartGood ht gf)) (associate P T F)
    rw [hj,ih (cartGood ht gf) (step T z) h,map_zero]

lemma four_vanish (hp : Good P) (z : reduced P) : powers 4 hp z = 0 := by
  apply (detects 4 hp z).mpr
  refine onGenerators (steps 4 P) 0 ?_ z.val
  intro E
  change steps 3 (cart P F) (step P (ofBundle _ E)) = 0
  rw [step_of]
  exact steps_vanish E 3 hp gf mu.val ((detects 3 gf mu).mp mu_four)
end Cross

theorem fourth : fourthType.{u} := by
  apply fourth_of_restriction
  intro X hx z
  rw [powers_four,four_vanish]
  rfl

theorem zero : zeroType.{u} := zero_of_fourth fourth

theorem short : shortType.{u} := short_of_zero zero

end IndexGeometry.TOP05.Antipodal
