import Mathlib.SetTheory.Ordinal.Family
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomFiberIntervalVanishing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomFiberRankTests
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomFiberNaturalControl

noncomputable section
open CategoryTheory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized
open BottSpaceSpec ThomFunctorSpec OrthogonalSpec Filtration UnitDescent
open JointGeometry.StableModels.SuspensionGeometry.Specs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Tail
open Restrictions
variable (D : Index ⥤ H) (Z : H) [Preadditive H]
variable (b : ∀ i, atStage D Z i)

/-- Finite linear combinations over the endomorphism ring of restricted future errors, allowing
the addition of arbitrary compatible sequences. -/
inductive Span (i : ℕ) : atStage D Z i → Prop
  | term (j : ℕ) (h : i ≤ j) : Span i (transition D h ≫ b j)
  | sectionValue (v : ∀ n, atStage D Z n)
      (hv : ∀ n m (h : n ≤ m), transition D h ≫ v m = v n) : Span i (v i)
  | sub {x y} : Span i x → Span i y → Span i (x - y)
  | post {x} : Span i x → ∀ v : Z ⟶ Z, Span i (x ≫ v)

lemma zero_mem (i : ℕ) : Span D Z b i 0 :=
  .sectionValue (fun _ => 0) (by intros; simp)

lemma add_mem {i : ℕ} {x y : atStage D Z i}
    (hx : Span D Z b i x) (hy : Span D Z b i y) : Span D Z b i (x + y) := by
  simpa using hx.sub ((zero_mem D Z b i).sub hy)

lemma restrict_mem {i j : ℕ} (h : i ≤ j) {x : atStage D Z j}
    (hx : Span D Z b j x) : Span D Z b i (transition D h ≫ x) := by
  induction hx with
  | term k e =>
    rw [← Category.assoc,← trans]
    exact .term _ _
  | sectionValue v hv =>
    rw [hv]
    exact .sectionValue v hv
  | post _ v ih =>
    rw [← Category.assoc]
    exact ih.post v
  | sub _ _ a c =>
    rw [Preadditive.comp_sub]
    exact a.sub c

lemma back_mem {i j : ℕ} (h : i ≤ j) {x : atStage D Z j}
    (hx : Span D Z b j x) : Span D Z b i (back D Z b h x) := by
  induction h using Nat.decreasingInduction with
  | self => simpa [back,Nat.decreasingInduction_self] using hx
  | of_succ m hm ih =>
    rw [show back D Z b _ x = b m + transition D (Nat.le_succ m) ≫ back D Z b hm x from
      Nat.decreasingInduction_succ_left (motive := fun n _ => atStage D Z n)
        (fun n _ a => b n + transition D (Nat.le_succ n) ≫ a) x hm _]
    apply add_mem D Z b _ (restrict_mem D Z b _ ih)
    simpa [transition] using (show Span D Z b m (transition D (le_refl m) ≫ b m) from .term m le_rfl)

/-- Only the individual errors need to be reproducible from arbitrarily
late terms after restriction to a fixed stage. -/
def Recurrent : Prop :=
  ∀ i : ℕ, ∃ j, ∃ h : i ≤ j, ∀ k (e : j ≤ k) (n : ℕ) (l : j ≤ n),
    ∃ z, Span D Z b k z ∧ transition D (h.trans e) ≫ z = transition D (h.trans l) ≫ b n

def Possible (i : ℕ) (x : atStage D Z i) : Prop :=
  ∀ k (h : i ≤ k), ∃ z, Span D Z b k z ∧ back D Z b h z = x

lemma late (r : Recurrent D Z b) (i : ℕ) :
    ∃ j, ∃ h : i ≤ j, ∀ x, Span D Z b j x → Possible D Z b i (back D Z b h x) := by
  obtain ⟨j,h,t⟩ := r i
  refine ⟨j,h,?_⟩
  intro x hx k a
  rcases le_total k j with e|e
  · exact ⟨_,back_mem D Z b e hx,(chain D Z b a e x).symm⟩
  have lift (u : atStage D Z j) (hu : Span D Z b j u) :
      ∃ z, Span D Z b k z ∧ transition D a ≫ z = transition D h ≫ u := by
    induction hu with
    | term n l =>
      rw [← Category.assoc,← trans]
      exact t k e n l
    | sectionValue v hv =>
      exact ⟨_,.sectionValue v hv,(hv i k a).trans (hv i j h).symm⟩
    | post _ v ih =>
      obtain ⟨s,hs,es⟩ := ih
      exact ⟨_,hs.post v,by rw [← Category.assoc,es,Category.assoc]⟩
    | sub _ _ p q =>
      obtain ⟨s,hs,es⟩ := p
      obtain ⟨v,hv,ev⟩ := q
      exact ⟨_,hs.sub hv,by rw [Preadditive.comp_sub,es,ev,Preadditive.comp_sub]⟩
  obtain ⟨z,hz,ez⟩ := lift _ (hx.sub (back_mem D Z b e (zero_mem D Z b k)))
  refine ⟨z,hz,?_⟩
  suffices back D Z b a z - back D Z b a 0 = back D Z b h x - back D Z b a 0 from sub_left_inj.mp this
  rw [linear_part,sub_zero,ez,← linear_part,← chain D Z b h e]

lemma solve (r : Recurrent D Z b) :
    ∃ x, TelescopeSpec.delta D Z x = fun i : Index => b i.down := by
  let V (i : ℕ) := {x // Possible D Z b i x}
  obtain ⟨j,h,hj⟩ := late D Z b r 0
  let v : V 0 := ⟨_,hj 0 (zero_mem D Z b j)⟩
  have lift (i : ℕ) (x : V i) :
      ∃ z : V (i+1), x.val = b i + transition D (Nat.le_succ i) ≫ z.val := by
    obtain ⟨k,e,he⟩ := late D Z b r (i+1)
    obtain ⟨z,hz,ez⟩ := x.property k (Nat.le_of_succ_le e)
    refine ⟨⟨_,he z hz⟩,?_⟩
    rw [← ez]
    exact Nat.decreasingInduction_succ_left (motive := fun n _ => atStage D Z n)
      (fun n _ a => b n + transition D (Nat.le_succ n) ≫ a) z e _
  choose f hf using lift
  let u : ∀ i, V i := Nat.rec v f
  refine ⟨fun i => (u i.down).val,?_⟩
  funext i
  change (u i.down).val - transition D (Nat.le_succ i.down) ≫ (f _ (u i.down)).val = b i.down
  exact sub_eq_iff_eq_add.mpr (hf _ _)

end Tail

variable {B : BU} {M : Realization B} {E G : Exhaustion B} {a : Operation M E}
  {D : DayModel} [p : Preadditive H] {S : H ≌ H} {z : ControlFamily M E S}
  {y : ∀ (P : Base B) i, (suspendedParts M G P).obj i ⟶ M.T P}

theorem fixed_after (hz : ControlTests D a S z) (Q : Base B) {Z : H} (v : M.T Q ⟶ Z)
    (r : Tail.Recurrent _ _ (errors z Q v)) :
    value D a Q ≫ v = v :=
  (hz Q Z v).mpr (Tail.solve _ _ _ r)

/-- Joint detection can use unrelated test bases. Only controlled errors
after postcomposition by the corresponding over-maps enter the criterion. -/
theorem vanishing_of_tests (hy : EdgeConditions M E a G y) (hz : ControlTests D a S z)
    (P : Base B)
    (detect : ∀ f : M.T P ⟶ M.T P, (∀ (Q : Base B) (u : Over Q P),
      Tail.Recurrent _ _ (errors z Q (M.arrow u)) → M.arrow u ≫ f = M.arrow u) → f = 𝟙 _) :
    ∃ x, TelescopeSpec.delta (suspendedParts M G P) (M.T P) x = y P := by
  apply (hy.1 P).mp
  apply (value_iff D a P).mp
  apply detect
  intro Q u r
  rw [value_natural]
  exact fixed_after hz Q _ r


namespace Tail
open Restrictions
variable {A : Index ⥤ H} {Z : H} (b : ∀ i, atStage A Z i)

/-- The images of the generated subgroups keep losing elements when
viewed from X through q. -/
def Escape {d : ℕ} {X : H} (q : X ⟶ A.obj ⟨d⟩) : Prop :=
  ∀ j (h : d ≤ j), ∃ k, ∃ e : j ≤ k, ∃ n, ∃ l : j ≤ n,
    ∀ t, Span A Z b k t →
      q ≫ transition A (h.trans e) ≫ t ≠ q ≫ transition A (h.trans l) ≫ b n

lemma escape_of_failure (bad : ¬ Recurrent A Z b) :
    ∃ i : ℕ, ∀ d (h : i ≤ d) (X : H) (p : A.obj ⟨i⟩ ⟶ X) (q : X ⟶ A.obj ⟨d⟩),
      p ≫ q = transition A h → Escape b (d := d) q := by
  unfold Recurrent at bad
  push Not at bad
  obtain ⟨i,hi⟩ := bad
  refine ⟨i,?_⟩
  intro d h X p q eq j a
  obtain ⟨k,e,n,l,hn⟩ := hi j (h.trans a)
  refine ⟨k,e,n,l,?_⟩
  intro t ht et
  apply hn t ht
  have f := congrArg (fun u => p ≫ u) et
  rw [← Category.assoc,← Category.assoc p q,eq,← Category.assoc,← Category.assoc,
    ← trans,← trans] at f
  exact f

end Tail

open Restrictions

/-- A failure persists in the controlled errors of the original filtration,
even after testing on a single connected enlarged part. -/
theorem connected_escape (hy : EdgeConditions M E a G y) (hz : ControlTests D a S z)
    (h : ∀ i, E.sets i ⊆ G.sets i) (P : Base B) (hp : ConnectedTest P)
    (cg : ∀ Q : Base B, ConnectedTest Q → ∀ i, PathConnectedSpace (part G Q i).X)
    (bad : ¬ ∃ x, TelescopeSpec.delta (suspendedParts M G P) (M.T P) x = y P)
    (s : Delay E G) (Q : Base B) (u : Over P Q) [Mono (M.arrow u)] :
    ∃ i : Index, PathConnectedSpace (part G P i).X ∧
      Tail.Escape (errors z P (M.arrow u)) (d := (s.idx i).down)
        ((L ⋙ S.functor).map ((s.intoLate M P).app i)) := by
  have fail : ¬ Tail.Recurrent _ _ (errors z P (M.arrow u)) := by
    intro r
    apply bad
    apply (hy.1 P).mp
    apply (value_iff D a P).mp
    rw [← cancel_mono (M.arrow u),Category.id_comp]
    exact fixed_after hz _ _ r
  obtain ⟨i,hi⟩ := Tail.escape_of_failure _ fail
  refine ⟨⟨i⟩,cg P hp _,hi _ (s.late ⟨i⟩) _
    ((L ⋙ S.functor).map ((Delay.intoLarger M P h).app ⟨i⟩)) _ ?_⟩
  rw [← Functor.map_comp]
  exact congrArg (L ⋙ S.functor).map
    (congrArg (fun f => NatTrans.app f ⟨i⟩) (s.factor M P h)).symm

open scoped unitInterval

/-- The source filtration may be changed by an arbitrary presentation
of the classifying map up to homotopy. Lifting gives an actual over-map
to the original target, with an invertible stable arrow. -/
theorem lifted_test (D : DayModel) (a : Operation M E) (w : M.Invariance) (P : Base B) (hp : ConnectedTest P)
    (Q : Base B) (g : C(Q.X,P.X)) (hg : JointTopology.Homotopy.HPi.Spec.weakEquivalence g)
    (c : (P.f.comp g).Homotopy Q.f) :
    ∃ u : Over Q P, g.Homotopic u.g ∧ IsIso (M.arrow u) := by
  let C : Base B := ⟨I × Q.X,c.toContinuousMap⟩
  let R : Base B := ⟨Q.X,P.f.comp g⟩
  let i : Over R C := ⟨sectionAt _ 0,c.map_zero_left⟩
  let j : Over Q C := ⟨sectionAt _ 1,c.map_one_left⟩
  let v : Over R P := ⟨g,fun _ => rfl⟩
  have hi := w i (sectionWeak _ 0)
  have hj := w j (sectionWeak _ 1)
  have hv := w v hg
  obtain ⟨⟨u,e,hu⟩,_⟩ := realize_transport D a (P := Q) w hp.2.1 g c
  refine ⟨u,e,?_⟩
  change M.arrow u = M.arrow j ≫ inv (M.arrow i) ≫ M.arrow v at hu
  rw [hu]
  infer_instance

theorem lifted_escape (hy : EdgeConditions M E a G y) (hz : ControlTests D a S z)
    (w : M.Invariance) (P : Base B) (hp : ConnectedTest P)
    (bad : ¬ ∃ x, TelescopeSpec.delta (suspendedParts M G P) (M.T P) x = y P)
    (Q : Base B) (g : C(Q.X,P.X)) (hg : JointTopology.Homotopy.HPi.Spec.weakEquivalence g)
    (c : (P.f.comp g).Homotopy Q.f) :
    ∃ u : Over Q P, g.Homotopic u.g ∧ IsIso (M.arrow u) ∧
      ¬ Tail.Recurrent _ _ (errors z Q (M.arrow u)) := by
  obtain ⟨u,e,hu⟩ := lifted_test D a w P hp Q g hg c
  refine ⟨u,e,hu,?_⟩
  intro r
  apply bad
  apply (hy.1 P).mp
  apply (value_iff D a P).mp
  rw [← cancel_epi (M.arrow u),Category.comp_id,value_natural]
  exact fixed_after hz _ _ r


namespace Tail
variable {A : Index ⥤ H} {Z : H} {b : ∀ i, atStage A Z i}
  {d : ℕ} {X : H} {q : X ⟶ A.obj ⟨d⟩}

/-- One fixed domain suffices. No earlier member of the sequence can
factor through a later one, even modulo a compatible family. -/
theorem Escape.sequence (esc : Escape b (d := d) q) :
    ∃ n : ℕ → ℕ, ∃ h : ∀ m, d ≤ n m, StrictMono n ∧
      let f := fun m => q ≫ transition A (h m) ≫ b (n m)
      ∀ i j : ℕ, i < j → ∀ (v : Z ⟶ Z) (w : ∀ r, atStage A Z r),
        (∀ r s (e : r ≤ s), transition A e ≫ w s = w r) →
        f i ≠ f j ≫ v - q ≫ w d := by
  have pick (j : ℕ) :
      ∃ n, ∃ h : d ≤ n, j ≤ n ∧ ∃ k, ∃ e : d ≤ k, ∀ t, Span A Z b k t →
        q ≫ transition A e ≫ t ≠ q ≫ transition A h ≫ b n := by
    obtain ⟨k,e,n,l,p⟩ := esc (max d j) (le_max_left _ _)
    exact ⟨n,_,(le_max_right _ _).trans l,k,_,p⟩
  choose n h p using pick
  choose k e t using fun j => (p j).2
  let a : ℕ → ℕ := Nat.rec 0 (fun _ r => max (n r + 1) (k r))
  have ha : StrictMono (fun i => n (a i)) := by
    apply strictMono_nat_of_lt_succ
    intro i
    exact (le_max_left (n (a i) + 1) (k (a i))).trans (p (a (i+1))).1
  refine ⟨fun i => n (a i),fun i => h (a i),ha,?_⟩
  intro f i j hij v w hw eq
  have l : k (a i) ≤ n (a j) :=
    (le_max_right _ _).trans ((p (a (i+1))).1.trans (ha.monotone hij))
  apply t (a i) _ (((Span.term (i := k (a i)) (n (a j)) l).post v).sub
    (.sectionValue w hw))
  simp only [Preadditive.comp_sub,hw,Category.assoc]
  rw [← Category.assoc (transition A (e (a i))) (transition A l),← trans]
  simpa only [f,Category.assoc] using eq.symm

end Tail

namespace Comparison
section
open CategoryTheory.Limits JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs


/-- The coproduct of the suspended stages identifies with the relative
object. Thus a prescribed family, including one from the control tests,
has a map out of that object. -/
lemma assemble (M : Realization B) (E : Exhaustion B) (P : Base B)
    (S : H ≌ H) (α : suspensionFunctor ⋙ L ≅ L ⋙ S.functor)
    {Z : H} (b : ∀ i, (suspendedParts M E P).obj i ⟶ Z) :
    ∃ l : rel M E P ⟶ Z, ∀ i, edge M E P i ≫ l = b i := by
  obtain ⟨X,Y,f,j,k,t,⟨hj⟩,⟨hk⟩,hf,ht⟩ := (tower E P).telescope M
  obtain ⟨h,hh⟩ := edge_iso (M := M) E P S α f j k hj hk hf t ht
  let A := filtered M E P ⋙ L
  let hj' := isColimitCofanMkObjOfIsColimit S.functor A.obj j hj
  let m := Cofan.IsColimit.desc hj' (fun i => α.inv.app (M.obj (part E P i)).E ≫ b i)
  refine ⟨h.inv ≫ m,fun i => ?_⟩
  have e : S.functor.map (j i) ≫ m =
      α.inv.app (M.obj (part E P i)).E ≫ b i := Cofan.IsColimit.fac hj' _ i
  rw [← cancel_epi (α.inv.app (M.obj (part E P i)).E),← Category.assoc,← hh,
    Category.assoc,Iso.hom_inv_id_assoc,e]

include p in
/-- The universal test given by a cofiber yields a source factor. -/
lemma factor_of_tests {X Y U : H} (f : X ⟶ Y) (g : U ⟶ Y)
    (h : ∀ (Z : H) (v : Y ⟶ Z), f ≫ v = 0 → g ≫ v = 0) :
    ∃ u : U ⟶ X, u ≫ f = g := by
  obtain ⟨A,B,k,s,t,hk⟩ := Triangles.strictRepresentative f
  have z : L.map k ≫ L.map (convenientCofiberInclusion k) = 0 :=
    (((Triangles.exactness p k).1 _).2 _).mpr ⟨𝟙 _,Category.id_comp _⟩
  rw [hk,Category.assoc,Category.assoc] at z
  have a : f ≫ t.hom ≫ L.map (convenientCofiberInclusion k) = 0 := by
    rw [← cancel_epi s.hom,comp_zero]
    exact z
  have b := h _ _ a
  obtain ⟨r,hr⟩ := (((Triangles.exactness p k).1 U).2 (g ≫ t.hom)).mp
    (by dsimp only; rw [Category.assoc]; exact b)
  change r ≫ L.map k = g ≫ t.hom at hr
  rw [hk] at hr
  exact ⟨r ≫ s.hom,(cancel_mono t.hom).mp (by rw [Category.assoc,Category.assoc]; exact hr)⟩

include p in
lemma source_factor {X Y : H} (f g : X ⟶ Y)
    (h : ∀ (Z : H) (v : Y ⟶ Z), f ≫ v = 0 → g ≫ v = 0) :
    ∃ u : X ⟶ X, u ≫ f = g := factor_of_tests f g h

/-- The obstruction can be tested using a single map to an arbitrary
target of one's choice, assembled from the prescribed components. -/
lemma assembled_test (P : Base B) (S : H ≌ H)
    (α : suspensionFunctor ⋙ L ≅ L ⋙ S.functor)
    {Y : H} (b : ∀ i, (filtered M E P ⋙ L ⋙ S.functor).obj i ⟶ Y) :
    ∃ l : rel M E P ⟶ Y,
      ∀ (Z : H) (v : Y ⟶ Z), (toRel M E P ≫ l) ≫ v = 0 ↔
        ∃ x, TelescopeSpec.delta (filtered M E P ⋙ L ⋙ S.functor) Z x =
          fun i => b i ≫ v := by
  obtain ⟨l,hl⟩ := assemble M E P S α
    (fun i => α.hom.app (M.obj (part E P i)).E ≫ b i)
  refine ⟨l,fun Z v => ?_⟩
  rw [Category.assoc]
  have e : toRel M E P ≫ l ≫ v = 0 ↔ ∃ u, boundary M E P ≫ u = l ≫ v :=
    ((Triangles.exactness p (M.map (fold E P))).2.1 Z).1 _
  rw [e,edge_delta_iff]
  let c := Functor.isoWhiskerLeft (filtered M E P) α
  refine (Controlled.delta_transport c Z _).trans ?_
  simp only [← Category.assoc (edge M E P _),hl]
  change (∃ x, TelescopeSpec.delta (filtered M E P ⋙ L ⋙ S.functor) Z x = fun i =>
    α.inv.app (M.obj (part E P i)).E ≫ (α.hom.app (M.obj (part E P i)).E ≫ b i) ≫ v) ↔ _
  simp only [Category.assoc,Iso.inv_hom_id_app_assoc]

open TelescopeSpec (next)

abbrev put (M : Realization B) (E : Exhaustion B) (P : Base B) (i : Index) : M.T (part E P i) ⟶ M.T (family E P) :=
  M.arrow (Union.injection (part E P) i)

lemma put_fold (M : Realization B) (E : Exhaustion B) (P : Base B) (i : Index) :
    put M E P i ≫ M.arrow (fold E P) = M.arrow (inc E P i) :=
  (arrowThen M (Union.injection (part E P) i) (fold E P)).symm

lemma finite_delta {A : Index ⥤ H} {Z : H} (b : ∀ i, A.obj i ⟶ Z)
    (hb : ∃ N : ℕ, ∀ i : Index, N ≤ i.down → b i = 0) :
    ∃ x, TelescopeSpec.delta A Z x = b := by
  apply Tail.solve A Z (fun n => b ⟨n⟩)
  obtain ⟨N,hN⟩ := hb
  intro i
  refine ⟨max i N,le_max_left _ _,?_⟩
  intro k e n l
  refine ⟨0,Tail.zero_mem _ _ _ k,?_⟩
  dsimp only
  rw [hN ⟨n⟩ ((le_max_right _ _).trans l),comp_zero,comp_zero]

/-- The lift tests arbitrary families out of the stage coproduct. -/
def Annihilates (z : ControlFamily M E S) (P : Base B)
    (k : M.T P ⟶ M.T (family E P)) : Prop :=
  ∀ (Z : H) (v : M.T (family E P) ⟶ Z),
    (∃ x, TelescopeSpec.delta (filtered M E P ⋙ L ⋙ S.functor) Z x =
      fun i => z P i ≫ put M E P (next i) ≫ v) → k ≫ v = 0

lemma Annihilates.finite {P : Base B} {k : M.T P ⟶ M.T (family E P)}
    (h : Annihilates z P k) {Z : H} (v : M.T (family E P) ⟶ Z)
    (hv : ∃ N : ℕ, ∀ i : Index, N ≤ i.down → put M E P i ≫ v = 0) :
    k ≫ v = 0 := by
  apply h Z v
  apply finite_delta
  obtain ⟨N,hN⟩ := hv
  exact ⟨N,fun i hi => by rw [hN (next i) (Nat.le_succ_of_le hi),comp_zero]⟩

theorem lift_control_for {v₀ : ∀ R : Base B, M.T R ⟶ M.T R} (hz : ControlTestsFor S z v₀)
    (α : suspensionFunctor ⋙ L ≅ L ⋙ S.functor) (P : Base B) :
    ∃ k : M.T P ⟶ M.T (family E P),
      k ≫ M.arrow (fold E P) = v₀ P - 𝟙 _ ∧
      Annihilates z P k ∧
      ∀ (X : H), CompactSpec.Compact X → ∀ x : X ⟶ M.T P, x ≫ k = 0 := by
  obtain ⟨l,hl⟩ := assembled_test (M := M) (E := E) P S α
    (fun i => z P i ≫ put M E P (next i))
  let r := toRel M E P ≫ l
  have test (Z : H) (v : M.T P ⟶ Z) :
      (r ≫ M.arrow (fold E P)) ≫ v = 0 ↔ (v₀ P - 𝟙 _) ≫ v = 0 := by
    rw [Preadditive.sub_comp,Category.id_comp,sub_eq_zero,hz P Z v,Category.assoc]
    simpa only [r,Category.assoc,← Category.assoc (put M E P _) (M.arrow (fold E P)),
      put_fold] using hl Z (M.arrow (fold E P) ≫ v)
  obtain ⟨u,hu⟩ := source_factor _ _ (fun Z v => (test Z v).mp)
  refine ⟨u ≫ r,by rw [Category.assoc,hu],?_,?_⟩
  · intro Z v hv
    have eq : r ≫ v = 0 := (hl Z v).mpr (by simpa only [Category.assoc] using hv)
    rw [Category.assoc,eq,comp_zero]
  · intro X hX x
    obtain ⟨i,t,ht⟩ := (Telescope.compactMaps _ _ ((tower E P).telescope M) X hX).1 (x ≫ u)
    change t ≫ M.arrow (inc E P i) = x ≫ u at ht
    have e : M.arrow (fold E P) ≫ toRel M E P = 0 :=
      (((Triangles.exactness p (M.map (fold E P))).1 _).2 _).mpr ⟨𝟙 _,Category.id_comp _⟩
    unfold r
    rw [← Category.assoc,← ht,← put_fold,Category.assoc,Category.assoc,← Category.assoc _ (toRel M E P),e,
      zero_comp,comp_zero,comp_zero]

theorem lift_control (hz : ControlTests D a S z)
    (α : suspensionFunctor ⋙ L ≅ L ⋙ S.functor) (P : Base B) :
    ∃ k : M.T P ⟶ M.T (family E P),
      k ≫ M.arrow (fold E P) = value D a P - 𝟙 _ ∧
      Annihilates z P k ∧
      ∀ (X : H), CompactSpec.Compact X → ∀ x : X ⟶ M.T P, x ≫ k = 0 := by
  exact lift_control_for hz α P

def advanceFamily (E : Exhaustion B) (P : Base B) : Over (family E P) (family E P) :=
  ⟨⟨fun x => ⟨next x.1,(grow E P (leOfHom (TelescopeSpec.step x.1))).g x.2⟩,
    continuous_sigma (fun i => (Union.injection (part E P) (next i)).g.continuous.comp
      (grow E P (leOfHom (TelescopeSpec.step i))).g.continuous)⟩,fun x => rfl⟩

abbrev diff (M : Realization B) (E : Exhaustion B) (P : Base B) :=
  𝟙 (M.T (family E P)) - M.arrow (advanceFamily E P)

lemma put_advance (M : Realization B) (E : Exhaustion B) (P : Base B) (i : Index) :
    put M E P i ≫ M.arrow (advanceFamily E P) =
      M.arrow (grow E P (leOfHom (TelescopeSpec.step i))) ≫ put M E P (next i) := by
  unfold put
  rw [← arrowThen,← arrowThen]
  rfl

lemma diff_exact (M : Realization B) (E : Exhaustion B) (P : Base B)
    {X : H} (x : X ⟶ M.T (family E P)) :
    (x ≫ M.arrow (fold E P) = 0 ↔ ∃ b, b ≫ diff M E P = x) ∧
    (CompactSpec.Compact X → x ≫ diff M E P = 0 → x = 0) := by
  obtain ⟨U,V,f,j,k,t,⟨hj⟩,⟨hk⟩,hf,ht⟩ := (tower E P).telescope M
  obtain ⟨r,hr⟩ := sum_iso hj (Union.strict_sum M (part E P))
  obtain ⟨s,hs⟩ := sum_iso hk (Union.strict_sum M (part E P))
  have hj' (i) : j i ≫ r.hom = put M E P i := hr i
  have hk' (i) : k i ≫ s.hom = put M E P i := hs i
  have eq : r.hom ≫ diff M E P = L.map f ≫ s.hom := by
    apply Cofan.IsColimit.hom_ext hj
    intro i
    change j i ≫ _ = j i ≫ _
    rw [← Category.assoc,hj',← Category.assoc,hf,Preadditive.sub_comp,hk',Category.assoc,hk']
    unfold diff
    erw [Preadditive.comp_sub,Category.comp_id,put_advance]
    rfl
  have leg : s.hom ≫ M.arrow (fold E P) = L.map (convenientCofiberInclusion f) ≫ t.hom := by
    apply Cofan.IsColimit.hom_ext hk
    intro i
    change k i ≫ _ = k i ≫ _
    rw [← Category.assoc,hk',put_fold,ht]
    rfl
  constructor
  · constructor
    · intro h
      have a : (x ≫ s.inv) ≫ L.map (convenientCofiberInclusion f) = 0 := by
        rw [← cancel_mono t.hom,Category.assoc,← leg,Category.assoc,Iso.inv_hom_id_assoc,h,zero_comp]
      obtain ⟨b,hb⟩ := (((Triangles.exactness p f).1 X).2 _).mp a
      change b ≫ L.map f = x ≫ s.inv at hb
      exact ⟨b ≫ r.hom,by rw [Category.assoc,eq,← Category.assoc,hb,Category.assoc,
        Iso.inv_hom_id,Category.comp_id]⟩
    · rintro ⟨b,rfl⟩
      unfold diff
      rw [Category.assoc,Preadditive.sub_comp,Category.id_comp,← arrowThen,
        show (advanceFamily E P).thenMap (fold E P) = fold E P from rfl,sub_self,comp_zero]
  · intro hc hx
    have zero : (x ≫ r.inv) ≫ L.map f = 0 := by
      rw [← cancel_mono s.hom,Category.assoc,← eq,Category.assoc,Iso.inv_hom_id_assoc,hx,zero_comp]
    have z0 := Telescope.compactMono (D := filtered M E P ⋙ L) hj hk (L.map f) hf hc _ zero
    exact (cancel_mono r.inv).mp (by rw [zero_comp]; exact z0)

/-- A map into the sum vanishes on compact sources and under all
finite-support postcompositions. -/
def Invisible {X : H} (M : Realization B) (E : Exhaustion B) (P : Base B)
    (x : X ⟶ M.T (family E P)) : Prop :=
  (∀ (U : H), CompactSpec.Compact U → ∀ t : U ⟶ X, t ≫ x = 0) ∧
  ∀ (Z : H) (v : M.T (family E P) ⟶ Z),
    (∃ N : ℕ, ∀ i : Index, N ≤ i.down → put M E P i ≫ v = 0) → x ≫ v = 0

lemma diff_reflects {X : H} (P : Base B) (x : X ⟶ M.T (family E P))
    (hx : Invisible M E P (x ≫ diff M E P)) : Invisible M E P x := by
  constructor
  · intro U hU t
    apply (diff_exact M E P (t ≫ x)).2 hU
    rw [Category.assoc]
    exact hx.1 U hU t
  · rintro Z v ⟨N,hN⟩
    induction N generalizing v with
    | zero =>
      have e : v = 0 := Union.joint M (part E P) _ _ (fun i => by
        rw [comp_zero]; exact hN i (Nat.zero_le _))
      rw [e,comp_zero]
    | succ n ih =>
      have a : x ≫ M.arrow (advanceFamily E P) ≫ v = 0 := by
        apply ih
        intro i hi
        rw [← Category.assoc,put_advance,Category.assoc,hN (next i) (Nat.succ_le_succ hi),comp_zero]
      have b := hx.2 Z v ⟨_,hN⟩
      unfold diff at b
      rw [Category.assoc,Preadditive.sub_comp,Category.id_comp,Preadditive.comp_sub,a,sub_zero] at b
      exact b

lemma put_familyMap {P Q : Base B} (u : Over P Q) (i : Index) :
    put M E P i ≫ M.arrow (familyMap E u) =
      M.arrow (Filtration.push E u i) ≫ put M E Q i := by
  unfold put
  rw [← arrowThen,← arrowThen]
  rfl

lemma natural_lifts {J : Exhaustion B} {P Q : Base B} (u : Over P Q)
    {x : M.T P ⟶ M.T (family J P)} {y : M.T Q ⟶ M.T (family J Q)}
    (hx : Invisible M J P x) (hy : Invisible M J Q y)
    (ex : x ≫ M.arrow (fold J P) = value D a P - 𝟙 _)
    (ey : y ≫ M.arrow (fold J Q) = value D a Q - 𝟙 _) :
    ∃ b, Invisible M J Q b ∧ b ≫ diff M J Q =
      x ≫ M.arrow (familyMap J u) - M.arrow u ≫ y := by
  have eq : M.arrow (familyMap J u) ≫ M.arrow (fold J Q) =
      M.arrow (fold J P) ≫ M.arrow u := by
    rw [← arrowThen,← arrowThen]
    rfl
  obtain ⟨b,hb⟩ := (diff_exact M J Q (x ≫ M.arrow (familyMap J u) - M.arrow u ≫ y)).1.mp
    (by rw [Preadditive.sub_comp,Category.assoc,eq,← Category.assoc,ex,Category.assoc,
      ey,Preadditive.comp_sub,Preadditive.sub_comp,value_natural,Category.comp_id,
      Category.id_comp,sub_self])
  refine ⟨b,diff_reflects Q b ?_,hb⟩
  rw [hb]
  constructor
  · intro U hU t
    rw [Preadditive.comp_sub,← Category.assoc,hx.1 U hU t,zero_comp,
      ← Category.assoc,hy.1 U hU,sub_self]
  · rintro Z v ⟨N,hN⟩
    rw [Preadditive.sub_comp,Category.assoc,Category.assoc,hy.2 Z v ⟨N,hN⟩,comp_zero,sub_zero]
    apply hx.2
    refine ⟨N,fun i hi => ?_⟩
    rw [← Category.assoc,put_familyMap,Category.assoc,hN i hi,comp_zero]

variable {K : Exhaustion B}

def widenPart (h : ∀ i, E.sets i ⊆ K.sets i) (P : Base B) (i : Index) : Over (part E P i) (part K P i) :=
  ⟨⟨fun x => ⟨x.val,h i x.property⟩,continuous_subtype_val.subtype_mk _⟩,fun _ => rfl⟩

def widen (h : ∀ i, E.sets i ⊆ K.sets i) (P : Base B) :
    Over (family E P) (family K P) :=
  ⟨⟨fun x => ⟨x.1,⟨x.2.val,h x.1 x.2.property⟩⟩,
    continuous_sigma (fun i => (Union.injection (part K P) i).g.continuous.comp
      (widenPart h P i).g.continuous)⟩,
    fun _ => rfl⟩

lemma widen_invisible (h : ∀ i, E.sets i ⊆ K.sets i) (P : Base B)
    {x : M.T P ⟶ M.T (family E P)} (hx : Invisible M E P x) :
    Invisible M K P (x ≫ M.arrow (widen h P)) := by
  constructor
  · intro U hU t
    rw [← Category.assoc,hx.1 U hU,zero_comp]
  · rintro Z v ⟨N,hN⟩
    rw [Category.assoc]
    apply hx.2
    refine ⟨N,fun i hi => ?_⟩
    let u : Over (part E P i) (part K P i) :=
      ⟨⟨fun x => ⟨x.val,h i x.property⟩,continuous_subtype_val.subtype_mk _⟩,fun _ => rfl⟩
    have e : put M E P i ≫ M.arrow (widen h P) = M.arrow u ≫ put M K P i := by
      unfold put
      rw [← arrowThen,← arrowThen]
      rfl
    rw [← Category.assoc,e,Category.assoc,hN i hi,comp_zero]

/-- One choice before testing any maps. The equations use ordinary
morphisms in the stable category, including for the correction terms. -/
structure LiftFamily (D : DayModel) (a : Operation M E) (K : Exhaustion B) where
  lift : ∀ P : Base B, M.T P ⟶ M.T (family K P)
  invisible : ∀ P, Invisible M K P (lift P)
  realizes : ∀ P, lift P ≫ M.arrow (fold K P) = value D a P - 𝟙 _

theorem LiftFamily.natural (k : LiftFamily D a K) {P Q : Base B} (u : Over P Q) :
    ∃ b, Invisible M K Q b ∧ b ≫ diff M K Q =
      k.lift P ≫ M.arrow (familyMap K u) - M.arrow u ≫ k.lift Q :=
  natural_lifts (a := a) (D := D) u (k.invisible P) (k.invisible Q) (k.realizes P) (k.realizes Q)

theorem LiftFamily.test (k : LiftFamily D a K) (hy : EdgeConditions M E a G y)
    (P : Base B) :
    (∃ x, TelescopeSpec.delta (suspendedParts M G P) (M.T P) x = y P) ↔
    ∃ b, Invisible M K P b ∧ b ≫ diff M K P = k.lift P := by
  rw [← hy.1 P,← value_iff D a P,← sub_eq_zero,← k.realizes,
    (diff_exact M K P (k.lift P)).1]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b,diff_reflects P b (hb.symm ▸ k.invisible P),hb⟩
  · rintro ⟨b,_,hb⟩
    exact ⟨b,hb⟩

theorem controlled_lifts (hz : ControlTests D a S z)
    (α : suspensionFunctor ⋙ L ≅ L ⋙ S.functor) (h : ∀ i, E.sets i ⊆ K.sets i) :
    ∃ k : LiftFamily D a K, ∀ P, ∃ x, Annihilates z P x ∧
      k.lift P = x ≫ M.arrow (widen h P) := by
  choose x hx ht hc using lift_control hz α
  have hi (P) : Invisible M E P (x P) :=
    ⟨hc P,fun _ v hv => (ht P).finite v hv⟩
  refine ⟨⟨fun P => x P ≫ M.arrow (widen h P),fun P => widen_invisible h P (hi P),?_⟩,
    fun P => ⟨x P,ht P,rfl⟩⟩
  intro P
  rw [Category.assoc,← arrowThen]
  exact hx P

/-- No compatibility of the maps on the different summands is required.
The target stage is constant on each connected part, and its classifying
image contains the entire source stage. -/
lemma summand {P Q : Base B} (hp : ConnectedTest P)
    (c : ∀ i, PathConnectedSpace (part G P i).X)
    (u : Over (family G P) (family K Q)) (i : Index) :
    ∃ j, G.sets i ⊆ K.sets j ∧ ∃ t : Over (part G P i) (part K Q j),
      (Union.injection (part G P) i).thenMap u =
        t.thenMap (Union.injection (part K Q) j) := by
  let v := (Union.injection (part G P) i).thenMap u
  let n : C((family K Q).X,ℕ) :=
    ⟨fun x => x.1.down,continuous_sigma (fun j => continuous_const (y := j.down))⟩
  letI := c i
  obtain ⟨x⟩ := (c i).nonempty
  let j := (v.g x).1
  have e (a : (part G P i).X) : (v.g a).1 = j := by
    have h : n (v.g a) = n (v.g x) :=
      PreconnectedSpace.constant inferInstance (n.comp v.g).continuous
    exact congrArg ULift.up h
  let b := v.thenMap (fold K Q)
  have m (a) : Q.f (b.g a) ∈ K.sets j := by
    rw [← e a]
    exact (v.g a).2.property
  let t : Over (part G P i) (part K Q j) :=
    ⟨⟨fun a => ⟨b.g a,m a⟩,b.g.continuous.subtype_mk _⟩,b.over⟩
  refine ⟨j,?_,t,?_⟩
  · intro y hy
    obtain ⟨z⟩ := (hp.2.2 y).nonempty
    let a : (part G P i).X := ⟨z.val,show P.f z.val ∈ G.sets i from z.property.symm ▸ hy⟩
    exact (show Q.f (b.g a) = y from (b.over a).trans z.property) ▸ m a
  · apply overExt
    intro a
    have ext (z : (family K Q).X) (h : z.1 = j) (p : Q.f z.2.val ∈ K.sets j) :
        z = ⟨j,⟨z.2.val,p⟩⟩ := by
      rcases z with ⟨l,w⟩
      change l = j at h
      subst l
      rfl
    exact ext (v.g a) (e a) (m a)

lemma eventually_late (G K : Exhaustion B) (unb : ¬ IsCompact (Set.univ : Set B.Space))
    (N : ℕ) : ∃ n : ℕ, ∀ (i j : Index), n ≤ i.down → G.sets i ⊆ K.sets j → N ≤ j.down := by
  have h : ¬ (Set.univ : Set B.Space) ⊆ K.sets ⟨N⟩ :=
    fun a => unb ((Set.Subset.antisymm (Set.subset_univ _) a) ▸ K.compact ⟨N⟩)
  obtain ⟨x,_,hx⟩ := Set.not_subset.mp h
  obtain ⟨r,hr⟩ := G.captures {x} isCompact_singleton
  refine ⟨r.down,fun i j hi he => ?_⟩
  by_contra! hj
  exact hx (K.mono (show j ≤ (⟨N⟩ : Index) from hj.le)
    (he (G.mono (show r ≤ i from hi) (hr (Set.mem_singleton x)))))

lemma Invisible.map {P Q : Base B} {X : H} {x : X ⟶ M.T (family G P)}
    (hx : Invisible M G P x) (hp : ConnectedTest P)
    (c : ∀ i, PathConnectedSpace (part G P i).X)
    (unb : ¬ IsCompact (Set.univ : Set B.Space))
    (u : Over (family G P) (family K Q)) :
    Invisible M K Q (x ≫ M.arrow u) := by
  constructor
  · intro U hU t
    rw [← Category.assoc,hx.1 U hU,zero_comp]
  · rintro Z v ⟨N,hN⟩
    rw [Category.assoc]
    apply hx.2
    obtain ⟨n,hn⟩ := eventually_late G K unb N
    refine ⟨n,fun i hi => ?_⟩
    obtain ⟨j,hj,t,ht⟩ := summand hp c u i
    have eq : put M G P i ≫ M.arrow u = M.arrow t ≫ put M K Q j := by
      unfold put
      rw [← arrowThen,ht,arrowThen]
    rw [← Category.assoc,eq,Category.assoc,hN j (hn i j hi hj),comp_zero]

/-- For a failure of vanishing, every lift of an equivalence to the
stage families yields a nonzero class, even if its triangular equations
only hold stably outside a finite initial segment. -/
theorem persistent (w : M.Invariance) (k : LiftFamily D a G)
    (hy : EdgeConditions M E a G y) (P : Base B) (hp : ConnectedTest P)
    (c : ∀ i, PathConnectedSpace (part G P i).X)
    (bad : ¬ ∃ x, TelescopeSpec.delta (suspendedParts M G P) (M.T P) x = y P)
    (Q : Base B) (u : Over P Q) [Mono (M.arrow u)]
    (v : Over (family G P) (family K Q))
    (comm : ∃ N : ℕ, ∀ i : Index, N ≤ i.down →
      put M G P i ≫ M.arrow v ≫ M.arrow (fold K Q) = M.arrow (inc G P i) ≫ M.arrow u) :
    Invisible M K Q (k.lift P ≫ M.arrow v) ∧
    ¬ ∃ b, b ≫ diff M K Q = k.lift P ≫ M.arrow v := by
  have unb : ¬ IsCompact (Set.univ : Set B.Space) := by
    intro h
    apply bad
    apply (hy.1 P).mp
    exact (value_iff D a P).mp (fixed_of_bounded D a w
      ⟨P.f,ContinuousMap.Homotopic.refl _,Set.univ,h,fun _ => trivial⟩)
  refine ⟨(k.invisible P).map hp c unb v,?_⟩
  intro h
  have z0 := (diff_exact M K Q _).1.mpr h
  have e : k.lift P ≫ (M.arrow v ≫ M.arrow (fold K Q) -
      M.arrow (fold G P) ≫ M.arrow u) = 0 := by
    obtain ⟨N,hN⟩ := comm
    apply (k.invisible P).2
    refine ⟨N,fun i hi => ?_⟩
    rw [Preadditive.comp_sub,hN i hi,← Category.assoc (put M G P i) (M.arrow (fold G P)),
      put_fold,sub_self]
  rw [Preadditive.comp_sub,← Category.assoc,z0,zero_sub,neg_eq_zero,← Category.assoc,
    k.realizes] at e
  apply bad
  apply (hy.1 P).mp
  apply (value_iff D a P).mp
  apply sub_eq_zero.mp
  exact (cancel_mono (M.arrow u)).mp (by rw [zero_comp]; exact e)

theorem persistent_models (w : M.Invariance) (hy : EdgeConditions M E a G y)
    (hz : ControlTests D a S z) (α : suspensionFunctor ⋙ L ≅ L ⋙ S.functor)
    (h : ∀ i, E.sets i ⊆ G.sets i)
    (cg : ∀ Q : Base B, ConnectedTest Q → ∀ i, PathConnectedSpace (part G Q i).X)
    (P : Base B) (hp : ConnectedTest P)
    (bad : ¬ ∃ x, TelescopeSpec.delta (suspendedParts M G P) (M.T P) x = y P) :
    ∃ k : LiftFamily D a G,
      (∀ Q, ∃ x, Annihilates z Q x ∧ k.lift Q = x ≫ M.arrow (widen h Q)) ∧
      ∀ (Q : Base B), ConnectedTest Q → ∀ (g : C(Q.X,P.X)),
        JointTopology.Homotopy.HPi.Spec.weakEquivalence g →
        (P.f.comp g).Homotopic Q.f →
        ∃ u : Over Q P, g.Homotopic u.g ∧ IsIso (M.arrow u) ∧
          ∀ (K : Exhaustion B) (v : Over (family G Q) (family K P)),
            (∃ N : ℕ, ∀ i : Index, N ≤ i.down →
              put M G Q i ≫ M.arrow v ≫ M.arrow (fold K P) = M.arrow (inc G Q i) ≫ M.arrow u) →
            Invisible M K P (k.lift Q ≫ M.arrow v) ∧
            ¬ ∃ b, b ≫ diff M K P = k.lift Q ≫ M.arrow v := by
  obtain ⟨k,hk⟩ := controlled_lifts hz α h
  refine ⟨k,hk,?_⟩
  rintro Q hQ g hg ⟨H⟩
  obtain ⟨u,eu,hu⟩ := lifted_test D a w P hp Q g hg H
  have bq : ¬ ∃ x, TelescopeSpec.delta (suspendedParts M G Q) (M.T Q) x = y Q := by
    intro e
    apply bad
    apply (hy.1 P).mp
    exact (value_iff D a P).mp ((invariant_iff D a u hu).mp
      ((value_iff D a Q).mpr ((hy.1 Q).mpr e)))
  exact ⟨u,eu,hu,fun _ v hv => persistent w k hy Q hQ (cg Q hQ) bq P u v hv⟩
end
end Comparison
end IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized
open CategoryTheory.Limits CategoryTheory BottSpaceSpec ThomFunctorSpec OrthogonalSpec Filtration UnitDescent.Restrictions
open JointGeometry.StableModels.SuspensionGeometry.Specs
open JointGeometry.StableExact.Specs JointGeometry.Spectra.Specs
open TelescopeSpec (next)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {B : BU} (M : Realization B) (E : Exhaustion B) [p : Preadditive H]
  (S : H ≌ H) (z : ControlFamily M E S) (P : Base B)

lemma intervalSum_self (i : Index) : intervalSum M E S z P (le_refl i) = 0 := by
  unfold intervalSum
  rw [Nat.decreasingInduction_self]

lemma intervalSum_step {i j : Index} (h : next i ≤ j) :
    intervalSum M E S z P (i := i) (j := j) (Nat.le_of_succ_le h) =
      z P i ≫ M.arrow (grow E P h) +
      (filtered M E P ⋙ L ⋙ S.functor).map (TelescopeSpec.step i) ≫ intervalSum M E S z P h :=
  Nat.decreasingInduction_succ_left
    (motive := fun k _ => (filtered M E P ⋙ L ⋙ S.functor).obj ⟨k⟩ ⟶ M.T (part E P j))
    (fun k hk x =>
      z P ⟨k⟩ ≫ M.arrow (grow E P (i := ⟨k+1⟩) (j := j) hk) +
      (filtered M E P ⋙ L ⋙ S.functor).map (TelescopeSpec.step ⟨k⟩) ≫ x)
    0 (show i.down < j.down from h) _

namespace Interval
variable {M E S z P}

lemma sum_back (z : ControlFamily M E S) (P : Base B) {Z : H} (v : M.T P ⟶ Z)
    {i j : ℕ} (h : i ≤ j) :
    intervalSum M E S z P (i := ⟨i⟩) (j := ⟨j⟩) h ≫ M.arrow (inc E P ⟨j⟩) ≫ v =
      back (domain M E S P) Z (errors z P v) h 0 := by
  induction h using Nat.decreasingInduction with
  | self => rw [intervalSum_self,zero_comp]; simp [back,Nat.decreasingInduction_self]
  | of_succ k hk ih =>
    rw [intervalSum_step M E S z P (i := ⟨k⟩) (j := ⟨j⟩) hk,Preadditive.add_comp,
      Category.assoc,Category.assoc,ih,← Category.assoc (M.arrow (grow E P _)),
      ← arrowThen]
    exact (Nat.decreasingInduction_succ_left
      (motive := fun n _ => atStage (domain M E S P) Z n)
      (fun n _ a => errors z P v n + transition (domain M E S P) (Nat.le_succ n) ≫ a)
      0 hk _).symm

/-- Each finite interval admits terminal data giving zero initial value
whenever the test kills the initial stage. -/
lemma zero_start (ht : IntervalTests M E S z) (P : Base B) {Z : H} (v : M.T P ⟶ Z)
    {i : ℕ} (hv : M.arrow (inc E P ⟨i⟩) ≫ v = 0) :
    extendible (domain M E S P) Z (errors z P v) i 0 := by
  intro j h
  obtain ⟨b,hb⟩ := ht P (i := ⟨i⟩) (j := ⟨j⟩) h Z (M.arrow (inc E P ⟨j⟩) ≫ v)
    (by rw [← Category.assoc,← arrowThen]; exact hv)
  refine ⟨-b,?_⟩
  have e := linear_part (domain M E S P) Z (errors z P v) h (-b) 0
  rw [sub_zero,Preadditive.comp_neg,← sum_back z P v h,hb] at e
  rw [sub_eq_iff_eq_add.mp e]
  exact neg_add_cancel _

section
variable (A : Index ⥤ H) (Z : H) (b : ∀ i, atStage A Z i)

/-- A homogeneous component which lifts any finite distance. -/
def Deep (i : ℕ) (x : atStage A Z i) : Prop :=
  ∀ j (h : i ≤ j), ∃ y : atStage A Z j, transition A h ≫ y = x

lemma deep_sub {i : ℕ} {x y : atStage A Z i} (hx : extendible A Z b i x)
    (hy : extendible A Z b i y) : Deep A Z i (x - y) := by
  intro j h
  obtain ⟨u,rfl⟩ := hx j h
  obtain ⟨v,rfl⟩ := hy j h
  exact ⟨u-v,(linear_part A Z b h u v).symm⟩

lemma shift {i : ℕ} {x : atStage A Z (i+1)} (hx : extendible A Z b (i+1) x) :
    extendible A Z b i (b i + transition A (Nat.le_succ i) ≫ x) := by
  intro j h
  rcases h.eq_or_lt with rfl|l
  · exact ⟨b i + transition A (Nat.le_succ i) ≫ x,by simp [back,Nat.decreasingInduction_self]⟩
  obtain ⟨v,rfl⟩ := hx j l
  exact ⟨v,Nat.decreasingInduction_succ_left (motive := fun n _ => atStage A Z n)
    (fun n _ a => b n + transition A (Nat.le_succ n) ≫ a) v l _⟩

lemma add_deep {i : ℕ} {x y : atStage A Z i} (hx : extendible A Z b i x)
    (hy : Deep A Z i y) : extendible A Z b i (x + y) := by
  intro j h
  obtain ⟨u,rfl⟩ := hx j h
  obtain ⟨v,rfl⟩ := hy j h
  refine ⟨u+v,?_⟩
  have e := linear_part A Z b h (u+v) u
  rw [add_sub_cancel_left] at e
  exact sub_eq_iff_eq_add'.mp e

/-- It suffices to lift just those homogeneous elements which already
lift every finite distance. No uniform bound on stabilization is used. -/
lemma assemble (ha : ∀ i, ∃ x, extendible A Z b i x)
    (hd : ∀ i x, Deep A Z i x → ∃ y, Deep A Z (i+1) y ∧
      transition A (Nat.le_succ i) ≫ y = x) :
    ∃ x, TelescopeSpec.delta A Z x = fun i : Index => b i.down := by
  let V (i : ℕ) := {x // extendible A Z b i x}
  obtain ⟨u,hu⟩ := ha 0
  have lift (i : ℕ) (x : V i) :
      ∃ y : V (i+1), x.val = b i + transition A (Nat.le_succ i) ≫ y.val := by
    obtain ⟨t,ht⟩ := ha (i+1)
    obtain ⟨s,hs,e⟩ := hd i _ (deep_sub A Z b x.property (shift A Z b ht))
    refine ⟨⟨t+s,add_deep A Z b ht hs⟩,?_⟩
    dsimp only
    rw [Preadditive.comp_add,e,← add_assoc,add_sub_cancel]
  choose f hf using lift
  let v : ∀ i, V i := Nat.rec ⟨u,hu⟩ f
  refine ⟨fun i => (v i.down).val,?_⟩
  funext i
  exact sub_eq_iff_eq_add.mpr (hf i.down (v i.down))
end


lemma global_prefix {A : Index ⥤ H} {Z : H}
    (b : ∀ i, atStage A Z i) (x : ∀ i, A.obj i ⟶ Z)
    (hx : TelescopeSpec.delta A Z x = fun i : Index => b i.down) (i : ℕ) :
    extendible A Z b i (x ⟨i⟩) := by
  intro j h
  refine ⟨x ⟨j⟩,?_⟩
  induction h using Nat.decreasingInduction with
  | self => simp [back,Nat.decreasingInduction_self]
  | of_succ k hk ih =>
    rw [show back A Z b _ (x ⟨j⟩) = b k + transition A (Nat.le_succ k) ≫
      back A Z b hk (x ⟨j⟩) from Nat.decreasingInduction_succ_left
        (motive := fun n _ => atStage A Z n)
        (fun n _ a => b n + transition A (Nat.le_succ n) ≫ a) (x ⟨j⟩) hk _,ih]
    exact (sub_eq_iff_eq_add.mp (congrFun hx ⟨k⟩)).symm

lemma back_expand (z : ControlFamily M E S) (P : Base B) {Z : H} (v : M.T P ⟶ Z)
    {i j : ℕ} (h : i ≤ j) (x : atStage (domain M E S P) Z j) :
    back (domain M E S P) Z (errors z P v) h x =
      transition (domain M E S P) h ≫ x +
        intervalSum M E S z P (i := ⟨i⟩) (j := ⟨j⟩) h ≫ M.arrow (inc E P ⟨j⟩) ≫ v := by
  rw [sum_back]
  have t := linear_part (domain M E S P) Z (errors z P v) h x 0
  rw [sub_zero] at t
  exact sub_eq_iff_eq_add.mp t

/-- At a fixed stage the set of indefinitely extendible initial values
depends only on the restriction of the test to that stage. -/
lemma transfer (ht : IntervalTests M E S z) (P : Base B) {Z : H} {v w : M.T P ⟶ Z}
    {i : ℕ} (e : M.arrow (inc E P ⟨i⟩) ≫ v = M.arrow (inc E P ⟨i⟩) ≫ w)
    {x} (hx : extendible (domain M E S P) Z (errors z P w) i x) :
    extendible (domain M E S P) Z (errors z P v) i x := by
  intro j h
  obtain ⟨a,ha⟩ := hx j h
  obtain ⟨b,hb⟩ := zero_start ht P (v-w) (i := i)
    (by rw [Preadditive.comp_sub,e,sub_self]) j h
  refine ⟨a+b,?_⟩
  rw [back_expand] at ha hb ⊢
  rw [Preadditive.comp_add,← ha]
  rw [Preadditive.comp_sub,Preadditive.comp_sub] at hb
  rw [← sub_eq_zero]
  convert hb using 1
  abel

variable {D : DayModel} {a : Operation M E}

/-- Either there is a homogeneous lifting failure, or even interpolation
on one fixed stage by invariant maps is impossible. -/
theorem obstruction (hz : ControlTests D a S z) (ht : IntervalTests M E S z)
    (Q : Base B) {Z : H} (v : M.T Q ⟶ Z) (bad : value D a Q ≫ v ≠ v) :
    (∃ i x, Deep (domain M E S Q) Z i x ∧
      ∀ y, Deep (domain M E S Q) Z (i+1) y →
        transition (domain M E S Q) (Nat.le_succ i) ≫ y ≠ x) ∨
    (∃ i : Index, ∀ w : M.T Q ⟶ Z, value D a Q ≫ w = w →
      M.arrow (inc E Q i) ≫ v ≠ M.arrow (inc E Q i) ≫ w) := by
  by_contra! h
  apply bad
  apply (hz Q Z v).mpr
  apply assemble (domain M E S Q) Z (errors z Q v) _ h.1
  intro i
  obtain ⟨w,hw,e⟩ := h.2 ⟨i⟩
  obtain ⟨x,hx⟩ := (hz Q Z w).mp hw
  exact ⟨_,transfer ht Q e (global_prefix (errors z Q w) x hx i)⟩

lemma delta_iff (hz : ControlTests D a S z) (P : Base B) :
    (∃ x, TelescopeSpec.delta (domain M E S P) (M.T P) x =
      fun i => z P i ≫ M.arrow (inc E P (next i))) ↔ value D a P = 𝟙 _ := by
  simpa only [domain,Category.comp_id] using (hz P (M.T P) (𝟙 _)).symm

/-- The same obstruction occurs on every equivalent connected presentation.
In the second alternative, there is one connected compact-base stage
on which no invariant map agrees with the lifted equivalence. -/
theorem lifted_obstruction (hz : ControlTests D a S z) (ht : IntervalTests M E S z)
    (w₀ : M.Invariance) (G : Exhaustion B) (h : ∀ i, E.sets i ⊆ G.sets i)
    (cg : ∀ R : Base B, ConnectedTest R → ∀ i, PathConnectedSpace (part G R i).X)
    (P : Base B) (hp : ConnectedTest P)
    (bad : ¬ ∃ x, TelescopeSpec.delta (domain M E S P) (M.T P) x =
      fun i => z P i ≫ M.arrow (inc E P (next i)))
    (Q : Base B) (hq : ConnectedTest Q) (g : C(Q.X,P.X))
    (hg : JointTopology.Homotopy.HPi.Spec.weakEquivalence g)
    (c : (P.f.comp g).Homotopy Q.f) :
    ∃ u : Over Q P, g.Homotopic u.g ∧ IsIso (M.arrow u) ∧
      ((∃ i x, Deep (domain M E S Q) (M.T P) i x ∧
        ∀ y, Deep (domain M E S Q) (M.T P) (i+1) y →
          transition (domain M E S Q) (Nat.le_succ i) ≫ y ≠ x) ∨
       (∃ i : Index, PathConnectedSpace (part G Q i).X ∧
         BoundedUpToHomotopy (part G Q i) ∧
         ∀ w : M.T Q ⟶ M.T P, value D a Q ≫ w = w →
           M.arrow (inc G Q i) ≫ M.arrow u ≠ M.arrow (inc G Q i) ≫ w)) := by
  obtain ⟨u,e,hu⟩ := lifted_test D a w₀ P hp Q g hg c
  have fail : value D a Q ≫ M.arrow u ≠ M.arrow u := by
    intro eq
    apply bad
    apply (delta_iff hz P).mpr
    rw [← cancel_epi (M.arrow u),Category.comp_id,value_natural]
    exact eq
  refine ⟨u,e,hu,(obstruction hz ht Q _ fail).imp_right ?_⟩
  rintro ⟨i,hi⟩
  refine ⟨i,cg Q hq i,⟨_,ContinuousMap.Homotopic.refl _,G.sets i,G.compact i,
    fun x => x.property⟩,?_⟩
  intro w hw agree
  apply hi w hw
  have t := congrArg (fun f => M.arrow (Comparison.widenPart h Q i) ≫ f) agree
  rw [← Category.assoc,← Category.assoc,← arrowThen] at t
  exact t

end Interval

/-- Concrete statement for the chosen exhaustion, used to separate the
infinite compatibility problem from the existential packaging. -/
def IntervalConclusion : Prop :=
  ∀ {B : BU} (F : BottSystem B) (M : Realization B) (w₀ : M.Invariance),
    let C := construction F M w₀
    ∀ (a : Operation M C.exhaustion) [Preadditive H] (S : H ≌ H)
      (_α : suspensionFunctor ⋙ L ≅ L ⋙ S.functor) (z : ControlFamily M C.exhaustion S),
      ControlTests C.day a S z → Extension.NaturalControl S z →
      IntervalTests M C.exhaustion S z →
      ∀ G : Exhaustion B, (∀ i, C.exhaustion.sets i ⊆ G.sets i) →
      (∀ Q : Base B, ConnectedTest Q → ∀ i, PathConnectedSpace (part G Q i).X) →
      ∀ P : Base B, ConnectedTest P →
        ∃ x, TelescopeSpec.delta (filtered M C.exhaustion P ⋙ L ⋙ S.functor) (M.T P) x =
          fun i => z P i ≫ M.arrow (inc C.exhaustion P (next i))

omit p in
theorem package_interval (proof : IntervalConclusion) : intervalVanishingSpec := by
  intro B F M w
  let C := construction F M w
  refine ⟨C.exhaustion,?_⟩
  intro a
  exact ⟨value C.day a,value_iff C.day a,fun u => value_natural C.day a u,proof F M w a⟩

end IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized.Interval
open CategoryTheory BottSpaceSpec ThomFunctorSpec OrthogonalSpec Filtration UnitDescent.Restrictions
open JointGeometry.StableModels.SuspensionGeometry.Specs
open TelescopeSpec (next)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable [p : Preadditive H]

/-- A square of towers with a correction at each node acts on the sets
of infinitely extendible initial values. -/
lemma affine_pull {A C : Index ⥤ H} {Z : H} (s : A ⟶ C)
    (b : ∀ i, atStage A Z i) (c : ∀ i, atStage C Z i) (t : ∀ i, atStage A Z i)
    (ht : ∀ i, b i - s.app ⟨i⟩ ≫ c i = t i - transition A (Nat.le_succ i) ≫ t (i+1))
    {i : ℕ} {x} (hx : extendible C Z c i x) :
    extendible A Z b i (t i + s.app ⟨i⟩ ≫ x) := by
  intro j h
  obtain ⟨y,rfl⟩ := hx j h
  clear hx
  refine ⟨t j + s.app ⟨j⟩ ≫ y,?_⟩
  induction h using Nat.decreasingInduction with
  | self => simp [back,Nat.decreasingInduction_self]
  | of_succ k hk ih =>
    have eq : transition A (Nat.le_succ k) ≫ s.app ⟨k+1⟩ =
        s.app ⟨k⟩ ≫ transition C (Nat.le_succ k) := s.naturality (TelescopeSpec.step ⟨k⟩)
    rw [show back A Z b _ _ = b k + transition A (Nat.le_succ k) ≫
          back A Z b hk (t j + s.app ⟨j⟩ ≫ y) from Nat.decreasingInduction_succ_left
          (motive := fun n _ => atStage A Z n)
          (fun n _ a => b n + transition A (Nat.le_succ n) ≫ a) _ hk _,
        show back C Z c _ y = c k + transition C (Nat.le_succ k) ≫ back C Z c hk y from
          Nat.decreasingInduction_succ_left (motive := fun n _ => atStage C Z n)
          (fun n _ a => c n + transition C (Nat.le_succ n) ≫ a) y hk _,
        ih,Preadditive.comp_add,Preadditive.comp_add,← Category.assoc,eq,Category.assoc,
        sub_eq_iff_eq_add.mp (ht k)]
    abel

variable {B : BU} {M : Realization B} {E : Exhaustion B} {S : H ≌ H}
    {z : ControlFamily M E S} {P Q : Base B}

abbrev action (M : Realization B) (E : Exhaustion B) (S : H ≌ H) (u : Over P Q) :
    domain M E S P ⟶ domain M E S Q := Functor.whiskerRight (Extension.act M E u) S.functor

/-- A map to a new base can be used separately at each starting stage.
All postcompositions use the same stage-valued correction for that map. -/
theorem natural_pull (hn : Extension.NaturalControl S z) (u : Over P Q) :
    ∃ t : ∀ i, (domain M E S P).obj i ⟶ M.T (part E Q i),
      ∀ (Z : H) (v : M.T Q ⟶ Z) (i : ℕ) (x : atStage (domain M E S Q) Z i),
        extendible (domain M E S Q) Z (errors z Q v) i x →
        extendible (domain M E S P) Z (errors z P (M.arrow u ≫ v)) i
          (t ⟨i⟩ ≫ M.arrow (inc E Q ⟨i⟩) ≫ v +
            (action M E S u).app ⟨i⟩ ≫ x) := by
  obtain ⟨t,ht⟩ := hn u
  refine ⟨t,?_⟩
  intro Z v i x hx
  let s := action M E S u
  refine affine_pull s _ _ (fun k => t ⟨k⟩ ≫ M.arrow (inc E Q ⟨k⟩) ≫ v) ?_ hx
  intro k
  have e := congrArg (fun f => f ≫ M.arrow (inc E Q (next ⟨k⟩)) ≫ v) (ht ⟨k⟩)
  have a : (Extension.act M E u).app (next ⟨k⟩) ≫ M.arrow (inc E Q (next ⟨k⟩)) =
      M.arrow (inc E P (next ⟨k⟩)) ≫ M.arrow u :=
    arrowSquare M (Filtration.push E u _) (inc E Q _) (inc E P _) u (fun _ => rfl)
  have d : (filtered M E Q ⋙ L).map (TelescopeSpec.step ⟨k⟩) ≫
      M.arrow (inc E Q (next ⟨k⟩)) = M.arrow (inc E Q ⟨k⟩) :=
    (arrowThen M (grow E Q (i := ⟨k⟩) (j := next ⟨k⟩) (Nat.le_succ k))
      (inc E Q _)).symm
  simp only [Preadditive.sub_comp,Category.assoc] at e
  rw [← Category.assoc _ (M.arrow (inc E Q _)) v,a,Category.assoc,
    ← Category.assoc ((filtered M E Q ⋙ L).map _) _ v,d] at e
  exact e


/-- Failure at a fixed source gives an obstruction uniform over all
target bases, even when only the initial-stage composite is prescribed. -/
theorem universal_obstruction {D : DayModel} {a : Operation M E}
    (hz : ControlTests D a S z) (hn : Extension.NaturalControl S z)
    (ht : IntervalTests M E S z) (P : Base B) {Z : H} (v : M.T P ⟶ Z)
    (bad : value D a P ≫ v ≠ v) :
    (∃ i x, Deep (domain M E S P) Z i x ∧
      ∀ y, Deep (domain M E S P) Z (i+1) y →
        transition (domain M E S P) (Nat.le_succ i) ≫ y ≠ x) ∨
    (∃ i : ℕ, ∀ (Q : Base B) (u : Over P Q) (w : M.T Q ⟶ Z),
      M.arrow (inc E P ⟨i⟩) ≫ v = M.arrow (inc E P ⟨i⟩) ≫ M.arrow u ≫ w →
      ∀ x, ¬ extendible (domain M E S Q) Z (errors z Q w) i x) := by
  by_contra! h
  apply bad
  apply (hz P Z v).mpr
  apply assemble (domain M E S P) Z (errors z P v) _ h.1
  intro i
  obtain ⟨Q,u,w,e,x,hx⟩ := h.2 i
  obtain ⟨_,pull⟩ := natural_pull hn u
  exact ⟨_,transfer ht P e (pull Z w i x hx)⟩

end IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized.Interval

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized.Interval
open CategoryTheory BottSpaceSpec ThomFunctorSpec OrthogonalSpec Filtration UnitDescent.Restrictions
open JointGeometry.StableModels.SuspensionGeometry.Specs
open TelescopeSpec (next)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace Rank
variable [p : Preadditive H] {A C : Index ⥤ H} {Z W : H}
  (b : ∀ i, atStage A Z i) (c : ∀ i, atStage C W i)


lemma prev_eq (i : ℕ) (y : atStage A Z (i+1)) :
    prev b i y = b i + transition A (Nat.le_succ i) ≫ y := rfl

lemma restrict {r s : Ordinal.{1}} (h : s ≤ r) {i x} (hx : viable b r i x) :
    viable b s i x := by
  rw [viable] at hx ⊢
  exact fun t ht => hx t (ht.trans_le h)

lemma from_solution (x : ∀ i, A.obj i ⟶ Z)
    (hx : TelescopeSpec.delta A Z x = fun i : Index => b i.down)
    (r : Ordinal.{1}) (i : ℕ) : viable b r i (x ⟨i⟩) := by
  induction r using WellFoundedLT.induction generalizing i with
  | ind r ih =>
    rw [viable]
    exact fun s hs => ⟨x ⟨i+1⟩,(sub_eq_iff_eq_add.mp (congrFun hx ⟨i⟩)).symm,ih s hs _⟩

/-- Bounding the rejection rounds of all possible successors gives
a successor which survives every round. -/
lemma lift {i : ℕ} {x : atStage A Z i} (h : ∀ r, viable b r i x) :
    ∃ y, prev b i y = x ∧ ∀ r, viable b r (i+1) y := by
  by_contra! fail
  let Y := {y // prev b i y = x}
  choose r hr using fun y : Y => fail y.val y.property
  have e := h (Order.succ (⨆ y, r y))
  rw [viable] at e
  obtain ⟨y,hy,ey⟩ := e _ (Order.lt_succ _)
  exact hr ⟨y,hy⟩ (restrict b (Ordinal.le_iSup r ⟨y,hy⟩) ey)

theorem solve (h : ∀ r, ∃ x, viable b r 0 x) :
    ∃ x, TelescopeSpec.delta A Z x = fun i : Index => b i.down := by
  let V (i : ℕ) := {x // ∀ r, viable b r i x}
  have start : Nonempty (V 0) := by
    by_contra fail
    have f (x : atStage A Z 0) : ∃ r, ¬ viable b r 0 x := by
      by_contra! e
      exact fail ⟨x,e⟩
    choose r hr using f
    obtain ⟨x,hx⟩ := h (⨆ x, r x)
    exact hr x (restrict b (Ordinal.le_iSup r x) hx)
  have step (i : ℕ) (x : V i) : ∃ y : V (i+1), prev b i y.val = x.val := by
    obtain ⟨y,hy,e⟩ := lift b x.property
    exact ⟨⟨y,e⟩,hy⟩
  choose f hf using step
  let u : ∀ i, V i := Nat.rec start.some f
  refine ⟨fun i => (u i.down).val,?_⟩
  funext i
  exact sub_eq_iff_eq_add.mpr (hf i.down (u i.down)).symm

/-- A morphism commuting with the affine transition maps preserves
every round, including limits. -/
lemma map (f : ∀ i, atStage A Z i → atStage C W i)
    (hf : ∀ i y, f i (prev b i y) = prev c i (f (i+1) y))
    (r : Ordinal.{1}) (i : ℕ) {x} (hx : viable b r i x) :
    viable c r i (f i x) := by
  induction r using WellFoundedLT.induction generalizing i with
  | ind r ih =>
    rw [viable] at hx ⊢
    intro s hs
    obtain ⟨y,rfl,hy⟩ := hx s hs
    exact ⟨_,(hf i y).symm,ih s hs _ hy⟩


lemma prev_viable {i y r} (hy : viable b r (i+1) y) :
    viable b r i (prev b i y) := by
  rw [viable]
  exact fun _ hs => ⟨_,rfl,restrict b hs.le hy⟩

lemma viable_next {i x r} : viable b (Order.succ r) i x ↔
    ∃ y, prev b i y = x ∧ viable b r (i+1) y := by
  rw [viable]
  refine ⟨fun h => h r (Order.lt_succ _),?_⟩
  rintro ⟨y,e,hy⟩ s hs
  exact ⟨y,e,restrict b (Order.lt_succ_iff.mp hs) hy⟩

/-- Finite rounds recover ordinary finite backward substitution. -/
lemma finite (n i : ℕ) (x : atStage A Z i) :
    viable b n i x ↔ ∃ y, back A Z b (Nat.le_add_right i n) y = x := by
  induction n generalizing i with
  | zero =>
    rw [Nat.cast_zero,viable]
    simp [back,Nat.decreasingInduction_self]
  | succ m ih =>
    rw [Nat.cast_succ,← Order.succ_eq_add_one,viable_next]
    have h : i + 1 + m = i + (m+1) := by omega
    have aux (k : ℕ) (hk : i+1+m = k) :
        (∃ y, prev b i y = x ∧ viable b m (i+1) y) ↔
          ∃ y, back A Z b (show i ≤ k by omega) y = x := by
      subst k
      have e (y : atStage A Z (i+1+m)) :
          back A Z b (show i ≤ i+1+m by omega) y =
            prev b i (back A Z b (Nat.le_add_right (i+1) m) y) :=
        Nat.decreasingInduction_succ_left (motive := fun n _ => atStage A Z n)
          (fun n _ a => b n + transition A (Nat.le_succ n) ≫ a) y (Nat.le_add_right (i+1) m) _
      constructor
      · rintro ⟨t,ht,hv⟩
        obtain ⟨y,rfl⟩ := (ih _ _).mp hv
        exact ⟨y,(e y).trans ht⟩
      · rintro ⟨y,rfl⟩
        exact ⟨_,(e y).symm,(ih _ _).mpr ⟨y,rfl⟩⟩
    exact aux _ h

variable {B : BU} {M : Realization B} {E : Exhaustion B} {S : H ≌ H}
  {z : ControlFamily M E S} {P Q : Base B}

theorem first_of_failure (P : Base B) (hp : ConnectedTest P)
    (bad : ¬ ∃ x, TelescopeSpec.delta (domain M E S P) (M.T P) x =
      fun i => z P i ≫ M.arrow (inc E P (next i))) :
    ∃ (Q : Base B), ∃ i r, First z Q i r := by
  let R : Set Ordinal.{1} := {r | ∃ Q : Base B, ConnectedTest Q ∧
    ∃ i, ∀ x, ¬ viable (baseErrors z Q) r i x}
  have h : R.Nonempty := by
    by_contra hn
    apply bad
    have t : ∀ r, ∃ x, viable (baseErrors z P) r 0 x := by
      intro r
      by_contra! e
      exact hn ⟨r,P,hp,0,e⟩
    simpa only [baseErrors,errors,Category.comp_id] using solve (baseErrors z P) t
  obtain ⟨r,⟨Q,hq,i,hi⟩,hm⟩ := wellFounded_lt.has_min R h
  refine ⟨Q,i,r,hq,hi,?_⟩
  intro s hs T hT j
  by_contra! e
  exact hm s ⟨T,hT,j,e⟩ hs

variable {i : ℕ} {r : Ordinal.{1}}

lemma First.nonzero (h : First z P i r) : r ≠ 0 := by
  rintro rfl
  apply h.empty 0
  rw [viable]
  exact fun _ hs => (not_lt_of_ge bot_le hs).elim

lemma First.later (h : First z P i r) (s : Ordinal.{1}) (hs : s < r) : Order.succ s < r := by
  by_contra! he
  obtain ⟨y,hy⟩ := h.earlier s hs P h.connected (i+1)
  exact h.empty _ (restrict _ he ((viable_next _).mpr ⟨y,rfl,hy⟩))

/-- Every finite list is rejected by a common earlier round. -/
lemma First.escape (h : First z P i r) (F : Set (atStage (domain M E S P) (M.T P) i))
    (hF : F.Finite) :
    ∃ s, s < r ∧ ∀ x ∈ F, ¬ viable (baseErrors z P) s i x := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨0,bot_lt_iff_ne_bot.mpr h.nonzero,by simp⟩
  | @insert x F _ _ ih =>
    obtain ⟨s,hs,he⟩ := ih
    have f := h.empty x
    rw [viable] at f
    push Not at f
    obtain ⟨t,ht,hx⟩ := f
    refine ⟨max s (Order.succ t),max_lt hs (h.later t ht),?_⟩
    rintro y (rfl|hy) hv
    · obtain ⟨u,e,hu⟩ := (viable_next _).mp (restrict _ (le_max_right _ _) hv)
      exact hx u e hu
    · exact he y hy (restrict _ (le_max_left _ _) hv)


abbrev Node (M : Realization B) (E : Exhaustion B) (S : H ≌ H) (P : Base B) :=
  atStage (domain M E S P) (M.T P)

/-- Simultaneous affine maps out of the identity test at Q. -/
def Square (z : ControlFamily M E S) (P Q : Base B) (v : M.T P ⟶ Z)
    (f : ∀ j, Node M E S Q j → atStage (domain M E S P) Z j) : Prop :=
  ∀ j y, f j (prev (baseErrors z Q) j y) =
    prev (errors z P v) j (f (j+1) y)

lemma Square.sub {v w : M.T P ⟶ Z} {f g}
    (hf : Square z P Q v f) (hg : Square z P Q w g) :
    Square z P Q (v-w) (fun j x => f j x - g j x) := by
  intro j y
  dsimp only
  rw [hf j y,hg j y]
  simp only [prev_eq,errors,Preadditive.comp_sub]
  abel

lemma Square.of_fixed {D : DayModel} {a : Operation M E}
    (hz : ControlTests D a S z) (Q : Base B) {v : M.T P ⟶ M.T P}
    (hv : value D a P ≫ v = v) :
    ∃ t : ∀ j, Node M E S P j, Square z P Q v (fun j _ => t j) := by
  obtain ⟨x,hx⟩ := (hz P _ v).mp hv
  refine ⟨fun j => x ⟨j⟩,?_⟩
  intro j _
  exact sub_eq_iff_eq_add.mp (congrFun hx ⟨j⟩)

lemma Square.controlled (hn : Extension.NaturalControl S z) (u : Over P Q) :
    ∃ t : ∀ j : Index, (domain M E S P).obj j ⟶ M.T (part E Q j),
    ∀ (Z : H) (v : M.T Q ⟶ Z), Square z P Q (M.arrow u ≫ v)
      (fun j x => t ⟨j⟩ ≫ M.arrow (inc E Q ⟨j⟩) ≫ v + (action M E S u).app ⟨j⟩ ≫ x ≫ v) := by
  obtain ⟨t,ht⟩ := hn u
  refine ⟨t,?_⟩
  intro Z v
  intro k y
  let s := action M E S u
  have n : transition (domain M E S P) (Nat.le_succ k) ≫ s.app ⟨k+1⟩ =
      s.app ⟨k⟩ ≫ transition (domain M E S Q) (Nat.le_succ k) :=
    s.naturality (TelescopeSpec.step ⟨k⟩)
  have e := congrArg (fun f => f ≫ M.arrow (inc E Q (next ⟨k⟩)) ≫ v) (ht ⟨k⟩)
  have a : (Extension.act M E u).app (next ⟨k⟩) ≫ M.arrow (inc E Q (next ⟨k⟩)) =
      M.arrow (inc E P (next ⟨k⟩)) ≫ M.arrow u :=
    arrowSquare M (Filtration.push E u _) (inc E Q _) (inc E P _) u (fun _ => rfl)
  have d : (filtered M E Q ⋙ L).map (TelescopeSpec.step ⟨k⟩) ≫
      M.arrow (inc E Q (next ⟨k⟩)) = M.arrow (inc E Q ⟨k⟩) :=
    (arrowThen M (grow E Q (i := ⟨k⟩) (j := next ⟨k⟩) (Nat.le_succ k))
      (inc E Q _)).symm
  simp only [Preadditive.sub_comp,Category.assoc] at e
  rw [← Category.assoc _ (M.arrow (inc E Q _)) v,a,Category.assoc,
    ← Category.assoc ((filtered M E Q ⋙ L).map _) _ v,d] at e
  have eq : errors z P (M.arrow u ≫ v) k - s.app ⟨k⟩ ≫ z Q ⟨k⟩ ≫ M.arrow (inc E Q (next ⟨k⟩)) ≫ v =
      t ⟨k⟩ ≫ M.arrow (inc E Q ⟨k⟩) ≫ v -
      transition (domain M E S P) (Nat.le_succ k) ≫ t ⟨k+1⟩ ≫ M.arrow (inc E Q ⟨k+1⟩) ≫ v := e
  simp only [prev_eq]
  rw [sub_eq_iff_eq_add.mp eq,Preadditive.add_comp,Preadditive.comp_add,Preadditive.comp_add]
  simp only [baseErrors,errors,Category.comp_id,Category.assoc]
  rw [← Category.assoc (transition (filtered M E P ⋙ L ⋙ S.functor) _) ((action M E S u).app _) _,n,Category.assoc]
  unfold s domain at *
  abel


lemma Square.of_over (hn : Extension.NaturalControl S z) (u : Over P Q)
    (v : M.T Q ⟶ Z) :
    ∃ t : ∀ j, atStage (domain M E S P) Z j, Square z P Q (M.arrow u ≫ v)
      (fun j x => t j + (action M E S u).app ⟨j⟩ ≫ x ≫ v) := by
  obtain ⟨t,ht⟩ := Square.controlled hn u
  exact ⟨fun j => t ⟨j⟩ ≫ M.arrow (inc E Q ⟨j⟩) ≫ v,ht Z v⟩

/-- Viable sets are cosets of the corresponding homogeneous sets,
including at limit rounds where no common lift was assumed. -/
lemma difference {d : ∀ j, atStage A Z j} (s : Ordinal.{1}) (j : ℕ)
    {x y : atStage A Z j} (hx : viable b s j x) (hy : viable d s j y) :
    viable (fun k => b k - d k) s j (x-y) := by
  induction s using WellFoundedLT.induction generalizing j with
  | ind s ih =>
    rw [viable] at hx hy ⊢
    intro l hl
    obtain ⟨a,rfl,ha⟩ := hx l hl
    obtain ⟨u,rfl,hu⟩ := hy l hl
    refine ⟨_,?_,ih l hl _ ha hu⟩
    simp only [prev_eq,Preadditive.comp_sub]
    abel

def homogeneous (A : Index ⥤ H) (Z : H) (s : Ordinal.{1}) (j : ℕ) :
    Set (atStage A Z j) := {x | viable (A := A) (Z := Z) (fun _ => 0) s j x}

lemma subtract {s : Ordinal.{1}} {j : ℕ} {x y : atStage A Z j}
    (hx : viable b s j x) (hy : viable b s j y) : x-y ∈ homogeneous A Z s j := by
  change viable (A := A) (Z := Z) (fun _ => 0) s j (x-y)
  simpa only [sub_self] using difference b s j hx hy

lemma translate {s : Ordinal.{1}} {j : ℕ} {x y : atStage A Z j}
    (hx : viable b s j x) (hy : y ∈ homogeneous A Z s j) : viable b s j (x-y) := by
  change viable (A := A) (Z := Z) (fun _ => 0) s j y at hy
  simpa only [sub_zero] using difference b s j hx hy

open UnitDescent CategoryTheory.Limits

section Pieces
variable (R : Base B) (E : Exhaustion B)

def pieceMap (j : ZerothHomotopy R.X) : Over (Union.piece R j) R :=
  ⟨⟨Subtype.val,continuous_subtype_val⟩,fun _ => rfl⟩

abbrev piecesAt (k : Index) (j : ZerothHomotopy R.X) := part E (Union.piece R j) k

/-- The topology on the preimage of a compact set need not be the sum
topology over components of R. The comparison is a weak equivalence. -/
def collect (k : Index) : Over (Union.unionBase (piecesAt R E k)) (part E R k) :=
  ⟨⟨fun x => (Filtration.push E (pieceMap R x.1) k).g x.2,
    continuous_sigma fun j => (Filtration.push E (pieceMap R j) k).g.continuous⟩,
    fun _ => rfl⟩

lemma collect_inj (k : Index) : Function.Injective (collect R E k).g := by
  rintro ⟨i,⟨⟨x,hx⟩,a⟩⟩ ⟨j,⟨⟨y,hy⟩,b⟩⟩ e
  have h : x = y := congrArg Subtype.val e
  subst y i j
  rfl

lemma collect_weak (k : Index) :
    JointTopology.Homotopy.HPi.Spec.weakEquivalence (collect R E k).g := by
  apply LevelModel.weakOfBoundary
  intro n a b eq
  let g : C(LevelSpec.Disk n,R.X) := (inc E R k).g.comp b
  let j := ZerothHomotopy.mk (g 0)
  have hg (x : LevelSpec.Disk n) : ZerothHomotopy.mk (g x) = j :=
    by
      let l : Path x (0 : LevelSpec.Disk n) :=
        ⟨⟨fun t k => unitInterval.symm t * x k,by fun_prop⟩,by ext k; simp,by ext k; simp⟩
      exact ZerothHomotopy.sound (l.map g.continuous)
  let p : C(LevelSpec.Disk n,(Union.piece R j).X) :=
    ⟨fun x => ⟨g x,hg x⟩,g.continuous.subtype_mk hg⟩
  let l : C(LevelSpec.Disk n,(piecesAt R E k j).X) :=
    ⟨fun x => ⟨p x,(b x).property⟩,p.continuous.subtype_mk _⟩
  refine ⟨⟨fun x => ⟨j,l x⟩,continuous_sigmaMk.comp l.continuous⟩,
    ContinuousMap.ext fun x => collect_inj R E k ?_,rfl⟩
  exact (DFunLike.congr_fun eq x).symm

lemma piece_bijective (M : Realization B) (S : H ≌ H) (w : M.Invariance)
    (k : ℕ) (T : H) :
    Function.Bijective (fun x : atStage (domain M E S R) T k =>
      fun j : ZerothHomotopy R.X => (action M E S (pieceMap R j)).app ⟨k⟩ ≫ x) := by
  let U := piecesAt R E ⟨k⟩
  let g := collect R E ⟨k⟩
  have : IsIso (M.arrow g) := w g (collect_weak R E _)
  obtain ⟨_,_,_,_,a,_,⟨ha⟩⟩ := Compactness.derivedWedge (fun j => (M.obj (U j)).E)
  obtain ⟨t,ht⟩ := sum_iso ha (Union.strict_sum M U)
  let e := S.functor.mapIso (t ≪≫ asIso (M.arrow g))
  let hc := isColimitCofanMkObjOfIsColimit S.functor (fun j => M.T (U j)) a ha
  have h (j : ZerothHomotopy R.X) :
      S.functor.map (a j) ≫ e.hom = (action M E S (pieceMap R j)).app ⟨k⟩ := by
    change S.functor.map (a j) ≫ S.functor.map (t.hom ≫ M.arrow g) =
      S.functor.map (M.arrow (Filtration.push E (pieceMap R j) ⟨k⟩))
    rw [← Functor.map_comp,← Category.assoc,ht]
    exact congrArg S.functor.map (arrowThen M (Union.injection U j) g).symm
  constructor
  · intro x y hxy
    apply (cancel_epi e.hom).mp
    apply Cofan.IsColimit.hom_ext hc
    intro j
    change S.functor.map (a j) ≫ e.hom ≫ x = S.functor.map (a j) ≫ e.hom ≫ y
    rw [← Category.assoc,← Category.assoc,h]
    exact congrFun hxy j
  · intro b
    let m := Cofan.IsColimit.desc hc b
    refine ⟨e.inv ≫ m,?_⟩
    funext j
    dsimp only
    rw [← h,Category.assoc,Iso.hom_inv_id_assoc]
    exact Cofan.IsColimit.fac hc b j

end Pieces


lemma assemble_components (hn : Extension.NaturalControl S z) (w : M.Invariance)
    (R : Base B) (s : Ordinal.{1}) (k : ℕ)
    (h : ∀ j, ∃ x, viable (baseErrors z (Union.piece R j)) s k x) :
    ∃ x, viable (baseErrors z R) s k x := by
  let J := ZerothHomotopy R.X
  let T := M.T R
  let U := Union.piece R
  let b' := fun j => errors z (U j) (M.arrow (pieceMap R j))
  let D (k : ℕ) := ∀ j : J, atStage (domain M E S (U j)) T k
  choose t ht using fun j : J => Square.of_over hn (pieceMap R j) (𝟙 T)
  let f (k : ℕ) (x : Node M E S R k) : D k :=
    fun j => t j k + (action M E S (pieceMap R j)).app ⟨k⟩ ≫ x
  have hf (j : J) : Square z (U j) R (M.arrow (pieceMap R j)) (fun n x => f n x j) := by
    simpa only [T,f,Category.comp_id] using ht j
  have bij (n) : Function.Bijective (f n) := by
    have b := piece_bijective R E M S w n T
    constructor
    · intro x y e
      exact b.1 (funext fun j => add_left_cancel (congrFun e j))
    · intro y
      obtain ⟨x,hx⟩ := b.2 (fun j => y j - t j n)
      exact ⟨x,funext fun j => (congrArg (t j n + ·) (congrFun hx j)).trans
        (add_sub_cancel _ _)⟩
  have build (l : Ordinal.{1}) (n : ℕ) (x : Node M E S R n)
      (hx : ∀ j, viable (b' j) l n (f n x j)) : viable (baseErrors z R) l n x := by
    induction l using WellFoundedLT.induction generalizing n with
    | ind l ih =>
      rw [viable]
      intro m hm
      have pick (j : J) : ∃ y, prev (b' j) n y = f n x j ∧ viable (b' j) m (n+1) y := by
        have a := hx j
        rw [viable] at a
        exact a m hm
      choose y ey hy using pick
      obtain ⟨u,eu⟩ := (bij (n+1)).2 y
      refine ⟨u,(bij n).1 ?_,ih m hm _ u ?_⟩
      · funext j
        exact ((hf j) n u).trans (by dsimp only; rw [eu]; exact ey j)
      · rw [eu]
        exact hy
  choose x hx using h
  obtain ⟨y,ey⟩ := (bij k).2 (fun j => x j ≫ M.arrow (pieceMap R j))
  refine ⟨y,build s k y ?_⟩
  intro j
  rw [ey]
  refine map (baseErrors z (U j)) (b' j) (fun _ a => a ≫ M.arrow (pieceMap R j))
    ?_ s k (hx j)
  intro n a
  simp only [prev_eq,baseErrors,b',errors,Preadditive.add_comp,Category.assoc,Category.comp_id]

/-- Before the first connected failure all bases have witnesses, even
if they have arbitrarily many components which are not open. -/
lemma First.all_earlier (h : First z P i r) (hn : Extension.NaturalControl S z)
    (w : M.Invariance) {s} (hs : s < r) (Q : Base B) (k : ℕ) :
    ∃ y, viable (baseErrors z Q) s k y := by
  obtain ⟨R,u,liftR,weak⟩ := lifting_replacement Q
  have : IsIso (M.arrow u) := w u weak
  have pieces (j : ZerothHomotopy R.X) :
      ∃ x, viable (baseErrors z (Union.piece R j)) s k x := by
    have hc := Union.connected R j
    have hl := liftR.piece j
    exact h.earlier _ hs _ ⟨hc,hl,hl.fiber hc⟩ k
  obtain ⟨x,hx⟩ := assemble_components hn w R s k pieces
  obtain ⟨t,ht⟩ := Square.of_over hn u (inv (M.arrow u))
  rw [IsIso.hom_inv_id] at ht
  exact ⟨_,map (baseErrors z R) (baseErrors z Q) (fun j x => t j + (action M E S u).app ⟨j⟩ ≫ x ≫ inv (M.arrow u)) ht s k hx⟩

/-- Nonstationarity is forced for the image of every affine comparison.
In this statement the linear part need only be supplied at the one
failing stage. -/
theorem First.drop (h : First z P i r) (w₀ : M.Invariance) (hn : Extension.NaturalControl S z)
    {f} (hf : Square z P Q (𝟙 _) f)
    (L₀ : Node M E S Q i → Node M E S P i)
    (lin : ∀ x y, L₀ (x-y) = f i x - f i y) (s : Ordinal.{1}) (hs : s < r) :
    ∃ t, s < t ∧ t < r ∧ ∃ d ∈ homogeneous (domain M E S Q) (M.T Q) s i,
      L₀ d ∉ L₀ '' homogeneous (domain M E S Q) (M.T Q) t i := by
  obtain ⟨x,hx⟩ := h.all_earlier hn w₀ hs Q i
  obtain ⟨k,hk,e⟩ := h.escape {f i x} (Set.finite_singleton _)
  let t := max k (Order.succ s)
  have ht : t < r := max_lt hk (h.later s hs)
  have st : s < t := (Order.lt_succ s).trans_le (le_max_right _ _)
  obtain ⟨y,hy⟩ := h.all_earlier hn w₀ ht Q i
  refine ⟨t,st,ht,y-x,subtract _ (restrict _ st.le hy) hx,?_⟩
  rintro ⟨d,hd,eq⟩
  have a := map (baseErrors z Q) (baseErrors z P) f hf t i hy
  have u : L₀ d ∈ homogeneous (domain M E S P) (M.T P) t i := by
    have q := map (baseErrors z Q) (baseErrors z P) f hf t i (translate _ hy hd)
    have l := subtract _ a q
    rw [← lin,sub_sub_cancel] at l
    exact l
  rw [eq,lin] at u
  have v := translate _ a u
  rw [sub_sub_cancel] at v
  exact e _ (Set.mem_singleton _) (restrict _ (le_max_left _ _) v)

/-- The first empty round stays empty at every later stage. -/
lemma First.advance (h : First z P i r) {j : ℕ} (e : i ≤ j) : First z P j r := by
  induction e with
  | refl => exact h
  | step _ ih =>
    exact ⟨h.connected,fun _ hx => ih.empty _ (prev_viable _ hx),h.earlier⟩

def compareAt (M : Realization B) (E : Exhaustion B) (S : H ≌ H)
    (u u' : Over P Q) (v v' : M.T Q ⟶ M.T P) (j : ℕ)
    (x : Node M E S Q j) : Node M E S P j :=
  (action M E S u).app ⟨j⟩ ≫ x ≫ v - (action M E S u').app ⟨j⟩ ≫ x ≫ v'

/-- A pair of over-maps whose stable composites give the identity
modulo a fixed test must exhibit nonstationarity on the same stage.
The two terms share a single input from the target tower. -/
theorem First.natural_drop {D : DayModel} {a : Operation M E}
    (h : First z P i r) (hz : ControlTests D a S z) (hn : Extension.NaturalControl S z)
    (w₀ : M.Invariance) (u u' : Over P Q) (v v' : M.T Q ⟶ M.T P)
    (fixed : let w := M.arrow u ≫ v - M.arrow u' ≫ v' - 𝟙 _
             value D a P ≫ w = w)
    (s : Ordinal.{1}) (hs : s < r) :
    ∃ t, s < t ∧ t < r ∧ ∃ d ∈ homogeneous (domain M E S Q) (M.T Q) s i,
      compareAt M E S u u' v v' i d ∉
        compareAt M E S u u' v v' i '' homogeneous (domain M E S Q) (M.T Q) t i := by
  obtain ⟨f,hf⟩ := Square.of_over hn u v
  obtain ⟨g,hg⟩ := Square.of_over hn u' v'
  obtain ⟨k,hk⟩ := Square.of_fixed hz Q fixed
  have e := (hf.sub hg).sub hk
  rw [sub_sub_cancel] at e
  refine h.drop w₀ hn e (compareAt M E S u u' v v' i) ?_ s hs
  intro x y
  simp only [compareAt,Preadditive.sub_comp,Preadditive.comp_sub]
  abel

/-- Thus a stagewise coincidence, even after two different stable
postcompositions, cannot reproduce the identity modulo a fixed test. -/
theorem First.no_matching {D : DayModel} {a : Operation M E}
    (h : First z P i r) (hz : ControlTests D a S z) (hn : Extension.NaturalControl S z)
    (w₀ : M.Invariance) (u u' : Over P Q) (v v' : M.T Q ⟶ M.T P)
    (eq : ∀ x : Node M E S Q i, (action M E S u).app ⟨i⟩ ≫ x ≫ v =
      (action M E S u').app ⟨i⟩ ≫ x ≫ v') :
    let w := M.arrow u ≫ v - M.arrow u' ≫ v' - 𝟙 _
    value D a P ≫ w ≠ w := by
  intro w hw
  obtain ⟨t,_,_,d,_,hd⟩ := h.natural_drop hz hn w₀ u u' v v' hw 0
    (bot_lt_iff_ne_bot.mpr h.nonzero)
  apply hd
  have hz0 : (0 : Node M E S Q i) ∈ homogeneous (domain M E S Q) (M.T Q) t i :=
    from_solution (A := domain M E S Q) (Z := M.T Q) (fun _ => 0) 0
      (by rw [map_zero]; rfl) t i
  exact ⟨0,hz0,by simp only [compareAt,eq,sub_self]⟩


lemma hom_back {j k : ℕ} (e : j ≤ k) {y : atStage A Z k}
    (hy : y ∈ homogeneous A Z r k) : transition A e ≫ y ∈ homogeneous A Z r j := by
  induction e using Nat.decreasingInduction with
  | self => simpa [transition] using hy
  | of_succ m hm ih =>
    rw [UnitDescent.Restrictions.trans A (Nat.le_succ m) hm,Category.assoc]
    change viable (A := A) (Z := Z) (fun _ => 0) r m _
    simpa only [prev_eq,zero_add] using
      prev_viable (A := A) (Z := Z) (fun _ => 0) (i := m) (r := r)
        (y := transition A hm ≫ y) ih

/-- Reserve finitely many successor rounds for a prescribed change
of stage, staying strictly below the first missing round. -/
lemma First.reserve (h : First z P i r) {j k : ℕ} (e : j ≤ k)
    (s : Ordinal.{1}) (hs : s < r) :
    ∃ l, s ≤ l ∧ l < r ∧ ∀ x ∈ homogeneous A Z l j,
      ∃ y ∈ homogeneous A Z s k, transition A e ≫ y = x := by
  induction e using Nat.decreasingInduction with
  | self => exact ⟨s,le_rfl,hs,fun x hx => ⟨x,hx,by simp [transition]⟩⟩
  | of_succ m hm ih =>
    obtain ⟨l,sl,hl,f⟩ := ih
    refine ⟨Order.succ l,sl.trans (Order.le_succ _),h.later l hl,?_⟩
    intro x hx
    obtain ⟨y,ey,hy⟩ := (viable_next (A := A) (Z := Z) (fun _ => 0)
      (i := m) (r := l) (x := x)).mp hx
    obtain ⟨v,hv,ev⟩ := f y hy
    refine ⟨v,hv,?_⟩
    rw [UnitDescent.Restrictions.trans A (Nat.le_succ m) hm,Category.assoc,ev]
    simpa only [prev_eq,zero_add] using ey

lemma comparison_commutes {j k : ℕ} (e : j ≤ k) (u u' : Over P Q)
    (v v' : M.T Q ⟶ M.T P) (x : Node M E S Q k) :
    transition (domain M E S P) e ≫ compareAt M E S u u' v v' k x =
      compareAt M E S u u' v v' j (transition (domain M E S Q) e ≫ x) := by
  have eq (g : Over P Q) : transition (domain M E S P) e ≫ (action M E S g).app ⟨k⟩ =
      (action M E S g).app ⟨j⟩ ≫ transition (domain M E S Q) e :=
    (action M E S g).naturality (homOfLE e)
  unfold compareAt
  rw [Preadditive.comp_sub,← Category.assoc,eq,← Category.assoc (transition _ _) _ _,eq]
  simp only [Category.assoc]

/-- Nonstationarity after restriction through an arbitrary factor of
the transition, with the same factor for all the postcompositions. -/
theorem First.factor_drop {D : DayModel} {a : Operation M E}
    (h : First z P i r) (hz : ControlTests D a S z) (hn : Extension.NaturalControl S z)
    {k : ℕ} (e : i ≤ k) {X : H} (l : (domain M E S P).obj ⟨i⟩ ⟶ X)
    (q : X ⟶ (domain M E S P).obj ⟨k⟩) (eq : l ≫ q = transition (domain M E S P) e)
    (w₀ : M.Invariance) (u u' : Over P Q) (v v' : M.T Q ⟶ M.T P)
    (fixed : let w := M.arrow u ≫ v - M.arrow u' ≫ v' - 𝟙 _
             value D a P ≫ w = w)
    (s : Ordinal.{1}) (hs : s < r) :
    ∃ t, s < t ∧ t < r ∧ ∃ d ∈ homogeneous (domain M E S Q) (M.T Q) s k,
      ∀ y ∈ homogeneous (domain M E S Q) (M.T Q) t k,
        q ≫ compareAt M E S u u' v v' k d ≠ q ≫ compareAt M E S u u' v v' k y := by
  obtain ⟨m,sm,hm,f⟩ := h.reserve (A := domain M E S Q) (Z := M.T Q) e s hs
  obtain ⟨t,mt,ht,x,hx,bad⟩ := h.natural_drop hz hn w₀ u u' v v' fixed m hm
  obtain ⟨d,hd,ed⟩ := f x hx
  refine ⟨t,sm.trans_lt mt,ht,d,hd,?_⟩
  intro y hy agree
  apply bad
  refine ⟨_,hom_back e hy,?_⟩
  have z' := congrArg (fun g => l ≫ g) agree
  rw [← Category.assoc,← Category.assoc,eq,comparison_commutes,comparison_commutes,ed] at z'
  exact z'.symm


lemma viable_omega (j : ℕ) (x : atStage A Z j) :
    viable b Ordinal.omega0 j x ↔ extendible A Z b j x := by
  constructor
  · intro hv k h
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    exact (finite b n j x).mp (restrict _ (Ordinal.natCast_lt_omega0 n).le hv)
  · intro hx
    rw [viable]
    intro s hs
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp hs
    have e := (finite b (n+1) j x).mpr (hx _ _)
    rw [Nat.cast_succ,← Order.succ_eq_add_one,viable_next] at e
    exact e

lemma First.lower (h : First z P i r) : Ordinal.omega0 ≤ r := by
  rcases Ordinal.eq_natCast_or_omega0_le r with ⟨n,rfl⟩|e
  · exact (h.empty _ ((finite _ n i _).mpr ⟨0,rfl⟩)).elim
  · exact e

/-- If the first failure occurs at the finite intersection, even a test
agreeing on the initial part cannot have an extendible starting value.
Otherwise all connected tests admit such values. -/
theorem First.finite_alternative (h : First z P i r)
    (ht : IntervalTests M E S z) (hn : Extension.NaturalControl S z) :
    (r = Ordinal.omega0 ∧
      ∀ (Q : Base B) (u : Over P Q) (v : M.T Q ⟶ M.T P),
        M.arrow (inc E P ⟨i⟩) ≫ M.arrow u ≫ v = M.arrow (inc E P ⟨i⟩) →
          ∀ x, ¬ extendible (domain M E S Q) (M.T P) (errors z Q v) i x) ∨
    (Ordinal.omega0 < r ∧ ∀ Q : Base B, ConnectedTest Q → ∀ j,
      ∃ y, extendible (domain M E S Q) (M.T Q) (baseErrors z Q) j y) := by
  rcases h.lower.eq_or_lt with e|e
  · refine Or.inl ⟨e.symm,?_⟩
    intro Q u v he x hx
    obtain ⟨t,f⟩ := natural_pull hn u
    have z' := transfer ht P (v := 𝟙 _) (w := M.arrow u ≫ v) (i := i)
      (by rw [Category.comp_id,he]) (f _ v i x hx)
    exact h.empty _ (e ▸ (viable_omega _ _ _).mpr z')
  · refine Or.inr ⟨e,?_⟩
    intro Q hq j
    obtain ⟨y,hy⟩ := h.earlier _ e Q hq j
    exact ⟨y,(viable_omega _ _ _).mp hy⟩

/-- One connected part, chosen independently of the new presentation,
detects strict losses of homogeneous images at arbitrarily late rounds
below r. The stable comparison is obtained by lifting the whole homotopy. -/
theorem First.lifted_drop {D : DayModel} {a : Operation M E} {G : Exhaustion B}
    (h : First z P i r) (hz : ControlTests D a S z) (hn : Extension.NaturalControl S z)
    (w : M.Invariance) (en : ∀ j, E.sets j ⊆ G.sets j)
    (cg : ∀ R : Base B, ConnectedTest R → ∀ j, PathConnectedSpace (part G R j).X)
    (δ : Delay E G) :
    PathConnectedSpace (part G P ⟨i⟩).X ∧ BoundedUpToHomotopy (part G P ⟨i⟩) ∧
    ∀ Q : Base B, ConnectedTest Q → ∀ g : C(P.X,Q.X),
      JointTopology.Homotopy.HPi.Spec.weakEquivalence g →
      (Q.f.comp g).Homotopic P.f →
      ∃ u : Over P Q, g.Homotopic u.g ∧ IsIso (M.arrow u) ∧
        let k := δ.idx ⟨i⟩
        let test := (L ⋙ S.functor).map ((δ.intoLate M P).app ⟨i⟩) ≫ (action M E S u).app k
        ∀ s, s < r → ∃ t, s < t ∧ t < r ∧
          ∃ d ∈ homogeneous (domain M E S Q) (M.T Q) s k.down,
            ∀ y ∈ homogeneous (domain M E S Q) (M.T Q) t k.down, test ≫ d ≠ test ≫ y := by
  refine ⟨cg P h.connected _,⟨_,ContinuousMap.Homotopic.refl _,G.sets ⟨i⟩,
    G.compact _,fun x => x.property⟩,?_⟩
  rintro Q hq g hg ⟨c⟩
  obtain ⟨u,e,hu⟩ := lifted_test D a w Q hq P g hg c
  refine ⟨u,e,hu,?_⟩
  intro k test s hs
  let l := (L ⋙ S.functor).map ((Delay.intoLarger M P en).app ⟨i⟩)
  let q := (L ⋙ S.functor).map ((δ.intoLate M P).app ⟨i⟩)
  have ef : l ≫ q = transition (domain M E S P) (i := i) (j := k.down) (δ.late ⟨i⟩) := by
    unfold l q
    rw [← Functor.map_comp]
    exact congrArg (L ⋙ S.functor).map
      (congrArg (fun f => NatTrans.app f ⟨i⟩) (δ.factor M P en)).symm
  obtain ⟨t,st,tr,d,hd,loss⟩ := h.factor_drop hz hn (δ.late ⟨i⟩) l q ef w u u
    (inv (M.arrow u)) 0 (by simp) s hs
  refine ⟨t,st,tr,d,hd,?_⟩
  intro y hy eq
  apply loss y hy
  have k' := congrArg (fun m => m ≫ inv (M.arrow u)) eq
  simpa only [compareAt,Limits.comp_zero,sub_zero,test,q,Category.assoc] using k'


/-- A comparison constant at one stage supplies a common witness
through the whole limit round, using a fresh input at each smaller
round. No surjectivity on homogeneous intersections is needed. -/
theorem First.constant {R : Base B} (h : First z P i r)
    (hn : Extension.NaturalControl S z) (w : M.Invariance)
    {v : M.T R ⟶ Z} {f} (hf : Square z R Q v f)
    {j : ℕ} {x : atStage (domain M E S R) Z j} (e : ∀ y, f j y = x) :
    viable (errors z R v) r j x := by
  rw [viable]
  intro s hs
  obtain ⟨y,hy⟩ := h.all_earlier hn w hs Q (j+1)
  exact ⟨_,(hf j y).symm.trans (e _),
    map (baseErrors z Q) (errors z R v) f hf s (j+1) hy⟩

/-- An over-map difference with a common stage and a test killing
the target stage gives zero starting value at the first missing round.
Here R and Q need not be connected. -/
theorem First.relative_zero {R : Base B} (h : First z P i r)
    (hn : Extension.NaturalControl S z) (w : M.Invariance)
    (u u' : Over R Q) (v : M.T Q ⟶ Z) {j : ℕ}
    (e : (Extension.act M E u).app ⟨j⟩ = (Extension.act M E u').app ⟨j⟩)
    (kill : M.arrow (inc E Q ⟨j⟩) ≫ v = 0) :
    viable (errors z R (M.arrow u ≫ v - M.arrow u' ≫ v)) r j 0 := by
  obtain ⟨t,ht⟩ := Square.controlled hn u
  obtain ⟨t',ht'⟩ := Square.controlled hn u'
  apply h.constant hn w ((ht Z v).sub (ht' Z v))
  intro y
  have a : (action M E S u).app ⟨j⟩ = (action M E S u').app ⟨j⟩ :=
    congrArg S.functor.map e
  simp only [kill,comp_zero,zero_add,a,sub_self]

/-- Transfer of a prescribed starting value, including at a limit
strictly beyond the intersection over finite intervals. -/
theorem First.relative_transfer {R : Base B} (h : First z P i r)
    (hn : Extension.NaturalControl S z) (w : M.Invariance)
    (u u' : Over R Q) (v : M.T Q ⟶ Z) {j : ℕ}
    (e : (Extension.act M E u).app ⟨j⟩ = (Extension.act M E u').app ⟨j⟩)
    (kill : M.arrow (inc E Q ⟨j⟩) ≫ v = 0)
    {a b : M.T R ⟶ Z} (eq : a - b = M.arrow u ≫ v - M.arrow u' ≫ v)
    {x} (ha : viable (errors z R a) r j x) :
    viable (errors z R b) r j x := by
  have t := h.relative_zero hn w u u' v e kill
  rw [← eq] at t
  have d := difference _ _ _ ha t
  unfold errors at d ⊢
  simpa only [Preadditive.comp_sub,sub_sub_cancel,sub_zero] using d

theorem all_iff (z : ControlFamily M E S) :
    (∀ P : Base B, ConnectedTest P →
      ∃ x, TelescopeSpec.delta (domain M E S P) (M.T P) x =
        fun i => z P i ≫ M.arrow (inc E P (next i))) ↔
      ¬ ∃ (Q : Base B), ∃ j l, First z Q j l := by
  constructor
  · rintro global ⟨Q,j,l,h⟩
    obtain ⟨x,hx⟩ := global Q h.connected
    exact h.empty _ (from_solution (baseErrors z Q) x
      (by simpa only [baseErrors,errors,Category.comp_id] using hx) l j)
  · intro h P hp
    by_contra bad
    exact h (first_of_failure P hp bad)

end Rank
end IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized.Interval
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized.Interval.ClosedPair
open CategoryTheory BottSpaceSpec ThomFunctorSpec OrthogonalSpec Filtration
open JointGeometry.Spectra.Specs Block UnitDescent Topology ThomLevels
open scoped unitInterval Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

structure Atlas {X Y D : BasedSpace.{0}} (j : BasedMap X Y) (l r : BasedMap Y D)
    (c : I → BasedMap X D) : Prop where
  cover : ∀ d : D, (∃ y, l y = d) ∨ (∃ y, r y = d) ∨ ∃ t x, c t x = d
  extend : ∀ (Z : BasedSpace.{0}) (f : BasedMap Y Z) (h : C(I × X,Z)),
    (∀ x, h (0,x) = f (j x)) → (∀ x, h (1,x) = Z.point) → (∀ t, h (t,X.point) = Z.point) →
    ∃ g : BasedMap D Z, (∀ y, g (l y) = f y) ∧ (∀ y, g (r y) = Z.point) ∧
      ∀ t x, g (c t x) = h (t,x)

variable {X Y D : BasedSpace.{0}} {j : BasedMap X Y} {l r : BasedMap Y D} {c : I → BasedMap X D}

lemma Atlas.transfer {U V W : BasedSpace.{0}} {a : BasedMap U V} {b d : BasedMap V W}
    {e : I → BasedMap U W} (p : Atlas j l r c) (u : U = X) (v : V = Y) (w : W = D)
    (ha : HEq a j) (hb : HEq b l) (hd : HEq d r) (he : ∀ t, HEq (e t) (c t)) :
    Atlas a b d e := by
  subst U V W
  rwa [eq_of_heq ha,eq_of_heq hb,eq_of_heq hd,show e = c from funext fun t => eq_of_heq (he t)]

lemma Atlas.suspend (p : Atlas j l r c) :
    Atlas (suspMap j) (suspMap l) (suspMap r) (fun t => suspMap (c t)) := by
  constructor
  · intro z
    refine Quot.inductionOn z ?_
    rintro ⟨s,y⟩
    rcases p.cover y with ⟨x,rfl⟩|⟨x,rfl⟩|⟨t,x,rfl⟩
    · exact .inl ⟨suspMk _ s x,rfl⟩
    · exact .inr (.inl ⟨suspMk _ s x,rfl⟩)
    · exact .inr (.inr ⟨t,suspMk _ s x,rfl⟩)
  intro Z f h h0 h1 hp
  let T := based C(I,Z) (ContinuousMap.const _ Z.point)
  let b : BasedMap Y T :=
    ⟨(⟨fun q => f (suspMk _ q.2 q.1),f.hom.continuous.comp
      ((continuous_suspMk _).comp continuous_swap)⟩ : C(Y × I,Z)).curry,by
        apply ContinuousMap.ext
        intro t
        change f (suspMk _ t Y.point) = Z.point
        rw [suspMk_eq_point (.inr (.inr rfl)),BasedMap.point_eq]⟩
  let k : C(I × X,T) :=
    (⟨fun q => h (q.1.1,suspMk _ q.2 q.1.2),h.continuous.comp
      (continuous_fst.fst.prodMk ((continuous_suspMk X).comp
        (continuous_snd.prodMk continuous_fst.snd)))⟩ : C((I × X) × I,Z)).curry
  obtain ⟨g,gl,gr,gc⟩ := p.extend T b k
    (fun x => ContinuousMap.ext fun t => h0 (suspMk X t x))
    (fun x => ContinuousMap.ext fun t => h1 (suspMk X t x)) (fun s => by
      apply ContinuousMap.ext
      intro t
      change h (s,suspMk _ t X.point) = Z.point
      rw [suspMk_eq_point (.inr (.inr rfl)),hp])
  let a : C(I × D,Z) := (ContinuousMap.uncurry (show C(D,C(I,Z)) from g.hom)).comp
    ⟨Prod.swap,continuous_swap⟩
  let ev (s : I) (v : T) := (show C(I,Z) from v) s
  have al s y : a (s,l y) = f (suspMk _ s y) := congrArg (ev s) (gl y)
  have ar s y : a (s,r y) = Z.point := congrArg (ev s) (gr y)
  have ac s t x : a (s,c t x) = h (t,suspMk _ s x) := congrArg (ev s) (gc t x)
  have ha (q : I × D) (e : q.1 = 0 ∨ q.1 = 1 ∨ q.2 = D.point) : a q = Z.point := by
    obtain ⟨s,d⟩ := q
    change s = 0 ∨ s = 1 ∨ d = D.point at e
    rcases e with e|e|rfl
    · rcases p.cover d with ⟨x,rfl⟩|⟨x,rfl⟩|⟨t,x,rfl⟩
      · rw [al,suspMk_eq_point (.inl e),BasedMap.point_eq]
      · exact ar _ _
      · rw [ac,suspMk_eq_point (.inl e),hp]
    · rcases p.cover d with ⟨x,rfl⟩|⟨x,rfl⟩|⟨t,x,rfl⟩
      · rw [al,suspMk_eq_point (.inr (.inl e)),BasedMap.point_eq]
      · exact ar _ _
      · rw [ac,suspMk_eq_point (.inr (.inl e)),hp]
    · exact congrArg (ev s) g.point_eq
  exact ⟨suspDesc a ha,fun y => Quot.inductionOn y fun q => al q.1 q.2,
    fun y => Quot.inductionOn y fun q => ar q.1 q.2,
    fun t x => Quot.inductionOn x fun q => ac q.1 t q.2⟩

variable {B : BU} (M : Realization B) (P : Base B) (A : Set P.X)

def subbase : Base B := ⟨A,P.f.comp ⟨Subtype.val,continuous_subtype_val⟩⟩
def incl : Over (subbase P A) P := ⟨⟨Subtype.val,continuous_subtype_val⟩,fun _ => rfl⟩
def doubleBase : Base B :=
  ⟨{z : I × P.X // z.1 = 0 ∨ z.1 = 1 ∨ z.2 ∈ A},
   P.f.comp ⟨fun z => z.val.2,continuous_subtype_val.snd⟩⟩
def sheet (t : I) (ht : t = 0 ∨ t = 1) : Over P (doubleBase P A) :=
  ⟨⟨fun x => ⟨(t,x),ht.imp_right Or.inl⟩,(continuous_const.prodMk continuous_id).subtype_mk _⟩,
    fun _ => rfl⟩
abbrev leftSide := sheet P A 0 (.inl rfl)
abbrev rightSide := sheet P A 1 (.inr rfl)
def track (t : I) : Over (subbase P A) (doubleBase P A) :=
  ⟨⟨fun x => ⟨(t,x.val),.inr (.inr x.property)⟩,
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩,fun _ => rfl⟩
def band : Base B := ⟨I × ↥A,(subbase P A).f.comp .snd⟩
def proj : Over (band P A) (subbase P A) := ⟨.snd,fun _ => rfl⟩
def strip : Over (band P A) (doubleBase P A) :=
  ⟨⟨fun x => ⟨(x.1,x.2.val),.inr (.inr x.2.property)⟩,
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩,
    fun _ => rfl⟩

lemma sheet_closed (t : I) (ht : t = 0 ∨ t = 1) : IsClosedEmbedding (sheet P A t ht).g := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap (sheet P A t ht).g.continuous
    (fun _ _ e => congrArg (fun z : (doubleBase P A).X => z.val.2) e)
  intro s hs
  have e : (sheet P A t ht).g '' s =
      {z : (doubleBase P A).X | z.val.1 = t} ∩ {z | z.val.2 ∈ s} := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨rfl,hx⟩
    · rintro ⟨a,b⟩
      exact ⟨_,b,Subtype.ext (Prod.ext (Eq.symm a) rfl)⟩
  rw [e]
  exact (isClosed_eq continuous_subtype_val.fst continuous_const).inter
    (hs.preimage continuous_subtype_val.snd)

lemma strip_closed (ha : IsClosed A) : IsClosedEmbedding (strip P A).g := by
  have h := IsClosedEmbedding.id (X := I) |>.prodMap ha.isClosedEmbedding_subtypeVal
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap (strip P A).g.continuous
    (fun _ _ e => h.injective (congrArg Subtype.val e))
  intro s hs
  have e : (strip P A).g '' s = Subtype.val ⁻¹' (Prod.map (id (α := I)) Subtype.val '' s) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,hx,rfl⟩
    · rintro ⟨x,hx,e⟩
      exact ⟨_,hx,Subtype.ext e⟩
  rw [e]
  exact (h.isClosedMap _ hs).preimage continuous_subtype_val

variable (n : ℕ)
abbrev K (R : Base B) := KSpace (Raw R M.A n)
abbrev leg {R T : Base B} (u : Over R T) : K M n R → K M n T :=
  kmap (rawMap u M.A n)

lemma raw_cover (x : K M n (doubleBase P A)) :
    (∃ y, leg M n (leftSide P A) y = x) ∨ (∃ y, leg M n (rightSide P A) y = x) ∨
      ∃ y, leg M n (strip P A) y = x := by
  change Raw (doubleBase P A) M.A n at x
  rcases x with ⟨⟨⟨⟨t,x⟩,e⟩,y⟩,b⟩|u
  · change t = 0 ∨ t = 1 ∨ x ∈ A at e
    rcases e with rfl|rfl|a
    · exact .inl ⟨inK (.inl ⟨(x,y),b⟩),rfl⟩
    · exact .inr (.inl ⟨inK (.inl ⟨(x,y),b⟩),rfl⟩)
    · exact .inr (.inr ⟨inK (.inl ⟨((t,⟨x,a⟩),y),b⟩),rfl⟩)
  · exact .inl ⟨inK (.inr u),rfl⟩

def time : K M n (band P A) → I :=
  Sum.elim (fun x : Supported (band P A) M.A n => x.val.1.1) (fun _ => 0) ∘ outK

lemma strip_eq (x : K M n (band P A)) :
    leg M n (strip P A) x =
      leg M n (track P A (time M P A n x)) (leg M n (proj P A) x) := by
  change Raw (band P A) M.A n at x
  cases x <;> rfl

variable {Z : BasedSpace.{0}} (f : BasedMap (level P M.A n) Z)
  (h : C(I × level (subbase P A) M.A n,Z))

def paste (x : Raw (doubleBase P A) M.A n) : Z :=
  match x with
  | .inr _ => Z.point
  | .inl z =>
    if a : z.val.1.val.2 ∈ A then
      h (z.val.1.val.1,ThomFunctorSpec.mk _ _ _ ⟨z.val.1.val.2,a⟩ z.val.2 z.property)
    else if z.val.1.val.1 = 0 then
      f (ThomFunctorSpec.mk _ _ _ z.val.1.val.2 z.val.2 z.property)
    else Z.point

lemma paste_pt (hp : ∀ t, h (t,(level (subbase P A) M.A n).point) = Z.point)
    (x : Raw (doubleBase P A) M.A n) (hx : infinity _ _ _ x) : paste M P A n f h x = Z.point := by
  rcases x with ⟨⟨⟨⟨t,x⟩,e⟩,y⟩,b⟩|u
  · unfold paste
    dsimp only
    split
    · rename_i a
      exact (congrArg (fun v => h (t,v)) (q_pt (P := subbase P A) (A := M.A)
        (r := n) (z := .inl ⟨(⟨x,a⟩,y),b⟩) hx)).trans (hp t)
    split
    · exact (congrArg f (q_pt (P := P) (A := M.A) (r := n)
        (z := .inl ⟨(x,y),b⟩) hx)).trans f.point_eq
    · rfl
  · rfl

lemma closed_glue (ha : IsClosed A) (g : K M n (doubleBase P A) → Z)
    (hl : Continuous (g ∘ leg M n (leftSide P A)))
    (hr : Continuous (g ∘ leg M n (rightSide P A)))
    (hc : Continuous (g ∘ leg M n (strip P A))) : Continuous g := by
  rw [continuous_iff_isClosed]
  intro s hs
  let l := leg M n (leftSide P A)
  let r := leg M n (rightSide P A)
  let c := leg M n (strip P A)
  have e : g ⁻¹' s = l '' ((g ∘ l) ⁻¹' s) ∪ r '' ((g ∘ r) ⁻¹' s) ∪ c '' ((g ∘ c) ⁻¹' s) := by
    ext x
    constructor
    · intro hx
      rcases raw_cover M P A n x with ⟨y,rfl⟩|⟨y,rfl⟩|⟨y,rfl⟩
      · exact .inl (.inl ⟨y,hx,rfl⟩)
      · exact .inl (.inr ⟨y,hx,rfl⟩)
      · exact .inr ⟨y,hx,rfl⟩
    · rintro ((⟨y,hx,rfl⟩|⟨y,hx,rfl⟩)|⟨y,hx,rfl⟩) <;> exact hx
  rw [e]
  exact (((closedK (closedRaw _ _ _ (sheet_closed P A 0 (.inl rfl)))).isClosedMap _ (hs.preimage hl)).union
    ((closedK (closedRaw _ _ _ (sheet_closed P A 1 (.inr rfl)))).isClosedMap _ (hs.preimage hr))).union
    ((closedK (closedRaw _ _ _ (strip_closed P A ha))).isClosedMap _ (hs.preimage hc))

lemma even (ha : IsClosed A) :
    Atlas (component M (incl P A) n) (component M (leftSide P A) n)
      (component M (rightSide P A) n) (fun t => component M (track P A t) n) := by
  constructor
  · intro d
    obtain ⟨x,rfl⟩ := (show IsQuotientMap (q (doubleBase P A) M.A n) from
      isQuotientMap_quot_mk).surjective d
    rcases raw_cover M P A n x with ⟨y,rfl⟩|⟨y,rfl⟩|⟨y,rfl⟩
    · exact .inl ⟨_,acts_raw (componentActs M _ n) y⟩
    · exact .inr (.inl ⟨_,acts_raw (componentActs M _ n) y⟩)
    · rw [strip_eq]
      exact .inr (.inr ⟨_,_,acts_raw (componentActs M _ n) _⟩)
  intro Z f h h0 h1 hp
  let g : K M n (doubleBase P A) → Z := paste M P A n f h
  have gl (x : K M n P) : g (leg M n (leftSide P A) x) = f (q P M.A n x) := by
    rcases x with ⟨⟨x,y⟩,b⟩|⟨⟩
    · change paste _ _ _ _ _ _ (.inl ⟨(⟨(0,x),_⟩,y),b⟩) = _
      simp only [paste,ite_true]
      split
      · rename_i a
        have e := h0 (q (subbase P A) M.A n (inK (.inl ⟨(⟨x,a⟩,y),b⟩)))
        rw [acts_raw (componentActs M _ n)] at e
        exact e
      · rfl
    · exact f.point_eq.symm
  have gr (x : K M n P) : g (leg M n (rightSide P A) x) = Z.point := by
    rcases x with ⟨⟨x,y⟩,b⟩|⟨⟩
    · change paste _ _ _ _ _ _ (.inl ⟨(⟨(1,x),_⟩,y),b⟩) = _
      simp only [paste,one_ne_zero,ite_false]
      split
      · exact h1 _
      · rfl
    · rfl
  have gc (t : I) (x : K M n (subbase P A)) :
      g (leg M n (track P A t) x) = h (t,q _ _ _ x) := by
    rcases x with ⟨⟨⟨x,a⟩,y⟩,b⟩|⟨⟩
    · change paste _ _ _ _ _ _ (.inl ⟨(⟨(t,x),_⟩,y),b⟩) = _
      simp only [paste,dite_eq_left a]
      rfl
    · exact (hp t).symm
  have cg : Continuous g := by
    apply closed_glue M P A n ha
    · exact (f.hom.continuous.comp (show Continuous (q P M.A n) from continuous_quot_mk)).congr
        fun x => (gl x).symm
    · exact continuous_const.congr fun x => (gr x).symm
    · have ct : Continuous (time M P A n) :=
        (continuous_sum_dom.mpr ⟨continuous_subtype_val.fst.fst,continuous_const⟩).comp ThomFunctor.forget
      have cq : Continuous (q (band P A) M.A n) := continuous_quot_mk
      apply (h.continuous.comp (ct.prodMk ((component M (proj P A) n).hom.continuous.comp cq))).congr
      intro x
      simp only [Function.comp_apply]
      rw [strip_eq,gc,acts_raw (componentActs M _ n)]
  let d : BasedMap (level (doubleBase P A) M.A n) Z :=
    ⟨⟨Quot.lift (paste M P A n f h) (fun a b e =>
      (paste_pt M P A n f h hp a e.1).trans (paste_pt M P A n f h hp b e.2).symm),
      (show IsQuotientMap (q (doubleBase P A) M.A n) from isQuotientMap_quot_mk).continuous_iff.mpr cg⟩,rfl⟩
  have sur (R : Base B) := (show IsQuotientMap (q R M.A n) from isQuotientMap_quot_mk).surjective
  refine ⟨d,?_,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := sur P y
    rw [acts_raw (componentActs M _ n)]
    exact gl x
  · intro y
    obtain ⟨x,rfl⟩ := sur P y
    rw [acts_raw (componentActs M _ n)]
    exact gr x
  · intro t y
    obtain ⟨x,rfl⟩ := sur _ y
    rw [acts_raw (componentActs M _ n)]
    exact gc t x

lemma stages (ha : IsClosed A) :
    Atlas ((M.map (incl P A)).hom.level n) ((M.map (leftSide P A)).hom.level n)
      ((M.map (rightSide P A)).hom.level n) (fun t => (M.map (track P A t)).hom.level n) := by
  obtain ⟨k,hk⟩ : ∃ k, n = 2*k ∨ n = 2*k+1 := ⟨n/2,by omega⟩
  rcases hk with rfl|rfl
  · exact (even M P A k ha).transfer ((M.obj _).stages k).1 ((M.obj _).stages k).1
      ((M.obj _).stages k).1 (M.formula _ k).choose_spec.1 (M.formula _ k).choose_spec.1
      (M.formula _ k).choose_spec.1 (fun t => (M.formula (track P A t) k).choose_spec.1)
  · exact (even M P A k ha).suspend.transfer ((M.obj _).stages k).2.1 ((M.obj _).stages k).2.1
      ((M.obj _).stages k).2.1 (M.formula _ k).choose_spec.2.1 (M.formula _ k).choose_spec.2.1
      (M.formula _ k).choose_spec.2.1 (fun t => (M.formula (track P A t) k).choose_spec.2.1)

open JointGeometry.StableExact.Biproducts.Specs
open JointGeometry.StableExact JointGeometry.StableExact.Specs
lemma cone (ha : IsClosed A) :
    ∃ d : (M.obj (doubleBase P A)).E ⟶ Triangles.raw (M.map (incl P A)),
      M.map (leftSide P A) ≫ d = Triangles.inc (M.map (incl P A)) ∧
      M.map (rightSide P A) ≫ d = constantConvenientMap _ _ := by
  let j := M.map (incl P A)
  have ex (k : ℕ) := (stages M P A k ha).extend _ (coneInclusion (j.hom.level k))
    (coneCylinder _) (coneCylinder_zero _) (coneCylinder_one _) (coneCylinder_point _)
  choose g gl gr gc using ex
  let d : (M.obj (doubleBase P A)).E ⟶ Triangles.raw j := ⟨⟨g,by
    intro k t x
    rcases (stages M P A k ha).cover x with ⟨y,rfl⟩|⟨y,rfl⟩|⟨s,y,rfl⟩
    · erw [← (M.map (leftSide P A)).hom.commute,gl,gl]
      rfl
    · erw [← (M.map (rightSide P A)).hom.commute,gr,gr,
        suspMk_eq_point (.inr (.inr rfl)),BasedMap.point_eq]
      rfl
    · erw [← (M.map (track P A s)).hom.commute,gc,gc]
      rfl⟩⟩
  exact ⟨d,ObjectProperty.hom_ext _ (SpectrumMap.ext gl),
    ObjectProperty.hom_ext _ (SpectrumMap.ext gr)⟩

lemma extend [p : Preadditive H] {T : H} (ha : IsClosed A)
    (v : M.T P ⟶ T) (hv : M.arrow (incl P A) ≫ v = 0) :
    ∃ u : M.T (doubleBase P A) ⟶ T, M.arrow (leftSide P A) ≫ u = v ∧
      M.arrow (rightSide P A) ≫ u = 0 := by
  obtain ⟨d,hl,hr⟩ := cone M P A ha
  obtain ⟨s,hs⟩ := (((Triangles.exactness p (M.map (incl P A))).1 T).1 v).mp hv
  refine ⟨L.map d ≫ L.map (Triangles.reflCone (M.map (incl P A))).hom ≫ s,?_,?_⟩
  · unfold Realization.arrow
    rw [← Category.assoc,← Functor.map_comp,hl,← Category.assoc,← Functor.map_comp]
    exact hs
  · unfold Realization.arrow
    erw [← Category.assoc,← Functor.map_comp,hr,Biproducts.localizationMap_constant,Limits.zero_comp]

lemma separate [p : Preadditive H] (E : Exhaustion B) (i : Index) {T : H}
    (v : M.T P ⟶ T) (hv : M.arrow (inc E P i) ≫ v = 0) :
    ∃ (Q : Base B) (u u' : Over P Q) (b : M.T Q ⟶ T),
      (Extension.act M E u).app i = (Extension.act M E u').app i ∧
      M.arrow (inc E Q i) ≫ b = 0 ∧ M.arrow u ≫ b = v ∧ M.arrow u' ≫ b = 0 := by
  let A := P.f ⁻¹' E.sets i
  let Q := doubleBase P A
  let : T2Space B.Space := B.tower.cw.hausdorff
  have ha : IsClosed A := (E.compact i).isClosed.preimage P.f.continuous
  obtain ⟨b,hl,hr⟩ := extend M P A ha v hv
  refine ⟨Q,leftSide P A,rightSide P A,b,?_,?_,hl,hr⟩
  · refine overHomotopy M (u := Filtration.push E (leftSide P A) i)
      (v := Filtration.push E (rightSide P A) i) ?_ ?_
    · exact ⟨⟨fun z => ⟨⟨(z.1,z.2.val),.inr (.inr z.2.property)⟩,z.2.property⟩,
        ((continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _).subtype_mk _⟩,
        fun _ => rfl,fun _ => rfl⟩
    · exact fun _ _ => rfl
  · let a : Over (part E Q i) (part E P i) :=
      ⟨⟨fun x => ⟨x.val.val.2,x.property⟩,
        ((continuous_subtype_val.comp continuous_subtype_val).snd).subtype_mk _⟩,fun _ => rfl⟩
    have e : M.arrow (inc E Q i) = M.arrow (a.thenMap ((inc E P i).thenMap (leftSide P A))) := by
      refine overHomotopy M ⟨⟨fun z =>
        ⟨(unitInterval.symm z.1 * z.2.val.val.1,z.2.val.val.2),.inr (.inr z.2.property)⟩,?_⟩,?_,?_⟩
        (fun _ _ => rfl)
      · have c := continuous_subtype_val.comp (continuous_subtype_val.comp
          (continuous_snd (X := I) (Y := (part E Q i).X)))
        exact (((unitInterval.continuous_symm.comp continuous_fst).mul c.fst).prodMk c.snd).subtype_mk _
      · intro x
        apply Subtype.ext
        exact Prod.ext (by simp; rfl) rfl
      · intro x
        apply Subtype.ext
        exact Prod.ext (by simp; rfl) rfl
    rw [e,arrowThen,arrowThen,Category.assoc,Category.assoc,hl,hv,Limits.comp_zero]
end IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized.Interval.ClosedPair

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized.Interval.Rank
open BottSpaceSpec ThomFunctorSpec OrthogonalSpec Filtration UnitDescent.Restrictions
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable [p : Preadditive H] {B : BU} {M : Realization B} {E : Exhaustion B} {S : H ≌ H}
  {z : ControlFamily M E S} {P Q R : Base B} {i j : ℕ} {r : Ordinal.{1}} {Z : H}

/-- At a first empty round, the entire surviving fiber of any test
depends only on its restriction to the initial stage. -/
theorem First.transfer (h : First z P i r) (hn : Extension.NaturalControl S z)
    (w : M.Invariance) {a b : M.T R ⟶ Z}
    (e : M.arrow (inc E R ⟨j⟩) ≫ a = M.arrow (inc E R ⟨j⟩) ≫ b)
    {x} (hx : viable (errors z R a) r j x) : viable (errors z R b) r j x := by
  obtain ⟨T,u,u',v,he,hv,hl,hr⟩ := ClosedPair.separate M R E ⟨j⟩ (a-b)
    (by rw [Preadditive.comp_sub,e,sub_self])
  exact h.relative_transfer hn w u u' v he hv (by rw [hl,hr,sub_zero]) hx

/-- Pull an arbitrary viable test back along an over-map. -/
lemma pull (hn : Extension.NaturalControl S z) (u : Over R Q)
    (v : M.T Q ⟶ Z) {x} (hx : viable (errors z Q v) r j x) :
    ∃ y, viable (errors z R (M.arrow u ≫ v)) r j y := by
  obtain ⟨t,ht⟩ := Square.controlled hn u
  let d (k : ℕ) := t ⟨k⟩ ≫ M.arrow (inc E Q ⟨k⟩) ≫ v
  let s := action M E S u
  refine ⟨_,map (errors z Q v) (errors z R (M.arrow u ≫ v))
    (fun k y => d k + s.app ⟨k⟩ ≫ y) ?_ r j hx⟩
  intro k y
  have eq := ht Z v k 0
  simp only [prev_eq,baseErrors,errors,Limits.comp_zero,Limits.zero_comp,add_zero,
    Category.comp_id,Category.assoc] at eq
  have n : transition (domain M E S R) (Nat.le_succ k) ≫ s.app ⟨k+1⟩ =
      s.app ⟨k⟩ ≫ transition (domain M E S Q) (Nat.le_succ k) :=
    s.naturality (TelescopeSpec.step ⟨k⟩)
  simp only [prev_eq]
  rw [Preadditive.comp_add,Preadditive.comp_add,← Category.assoc _ (s.app ⟨k+1⟩) y,n,
    Category.assoc,← add_assoc,← add_assoc]
  apply congrArg (· + s.app ⟨k⟩ ≫ transition (domain M E S Q) (Nat.le_succ k) ≫ y)
  simpa only [errors,Category.assoc,d,s] using eq

/-- No interpolation at even one stage through any auxiliary base,
without requiring that base to have connected fibers. -/
theorem First.no_interpolation (h : First z P i r) (hn : Extension.NaturalControl S z)
    (w : M.Invariance) (u : Over P Q) (v : M.T Q ⟶ M.T P)
    (e : M.arrow (inc E P ⟨i⟩) ≫ M.arrow u ≫ v = M.arrow (inc E P ⟨i⟩)) :
    ∀ x, ¬ viable (errors z Q v) r i x := by
  intro x hx
  obtain ⟨y,hy⟩ := pull hn u v hx
  exact h.empty y (h.transfer hn w (b := 𝟙 _) (by rw [Category.comp_id,e]) hy)


open JointGeometry.Spectra.Specs

/-- The image in the relative spectrum is homogeneous through every
earlier round. This is stronger than having separate extensions over
each finite interval. -/
theorem First.relative_image (h : First z P i r) (hn : Extension.NaturalControl S z)
    (w : M.Invariance) (v : M.T R ⟶ Z) (hv : M.arrow (inc E R ⟨j⟩) ≫ v = 0)
    {s : Ordinal.{1}} (hs : s ≤ r) {x} (hx : viable (baseErrors z R) s j x) :
    x ≫ v ∈ homogeneous (domain M E S R) Z s j := by
  have hz : viable (errors z R (0 : M.T R ⟶ Z)) r j 0 := by
    apply from_solution _ 0
    rw [map_zero]
    funext k
    simp only [errors,Limits.comp_zero,Pi.zero_apply]
  have a := h.transfer hn w (b := v) (by rw [Limits.comp_zero,hv]) hz
  have b : viable (errors z R v) s j (x ≫ v) := by
    refine map (baseErrors z R) (errors z R v) (fun _ u => u ≫ v) ?_ s j hx
    intro k y
    simp only [prev_eq,baseErrors,errors,Preadditive.add_comp,Category.assoc,Category.id_comp]
  simpa only [sub_zero] using subtract _ b (restrict _ hs a)

/-- Either viable values are present arbitrarily late inside the
image of the stage itself, or homogeneous liftability through the
relative spectrum fails permanently, even for elements that lift
as individual morphisms. -/
theorem First.cofiber_alternative (h : First z P i r)
    (hn : Extension.NaturalControl S z) (w : M.Invariance) :
    let a := inc E P ⟨i⟩
    let q := L.map (convenientCofiberInclusion (M.map a))
    (∀ s, s < r → ∃ b : (domain M E S P).obj ⟨i⟩ ⟶ M.T (part E P ⟨i⟩),
      viable (baseErrors z P) s i (b ≫ M.arrow a)) ∨
    ∃ s, s < r ∧ ∀ t, s ≤ t → t < r →
      ∃ y, viable (baseErrors z P) t i y ∧
        y ≫ q ∈ homogeneous (domain M E S P) _ t i ∧
        ∀ d ∈ homogeneous (domain M E S P) (M.T P) s i, d ≫ q ≠ y ≫ q := by
  intro a q
  by_cases k : ∀ s, s < r → ∃ b : (domain M E S P).obj ⟨i⟩ ⟶ M.T (part E P ⟨i⟩),
      viable (baseErrors z P) s i (b ≫ M.arrow a)
  · exact .inl k
  push Not at k
  obtain ⟨s,hs,bad⟩ := k
  refine .inr ⟨s,hs,?_⟩
  intro t st tr
  obtain ⟨y,hy⟩ := h.earlier t tr P h.connected i
  have zero : M.arrow a ≫ q = 0 :=
    (((Triangles.exactness p (M.map a)).1 _).2 _).mpr ⟨𝟙 _,Category.id_comp _⟩
  refine ⟨y,hy,h.relative_image hn w q zero tr.le hy,?_⟩
  intro d hd e
  have kill : (y-d) ≫ q = 0 := by rw [Preadditive.sub_comp,e,sub_self]
  obtain ⟨b,hb⟩ := (((Triangles.exactness p (M.map a)).1 _).2 (y-d)).mp kill
  change b ≫ M.arrow a = y-d at hb
  apply bad b
  rw [hb]
  exact translate _ (restrict _ st hy) hd

end IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized.Interval.Rank

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized.Interval.Rank
open BottSpaceSpec ThomFunctorSpec OrthogonalSpec Filtration UnitDescent.Restrictions
open CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

lemma hom_small (A B : H) : Small.{0} (A ⟶ B) := by
  obtain ⟨E,rfl⟩ := (Localization.Construction.objEquiv convenientStableEquivalence).surjective A
  obtain ⟨F,rfl⟩ := (Localization.Construction.objEquiv convenientStableEquivalence).surjective B
  obtain ⟨X,q,hX,_,hq⟩ := JointGeometry.CWReplacement.cwReplacement E
  obtain ⟨Q,η,h⟩ := spectrification.{0}
  have iq : IsIso (L.map q) := convenientStableEquivalence.Q_inverts _ hq
  have it : IsIso (L.map (η.app F)) := convenientStableEquivalence.Q_inverts _ (h F).2
  have hs : Small.{0} (X ⟶ Q.obj F) := small_of_injective.{0} (f := fun u : X ⟶ Q.obj F => fun n => (u.hom.level n).hom) (fun f g e => ObjectProperty.hom_ext _ (SpectrumMap.ext fun n x => DFunLike.congr_fun (congrFun e n) x))
  apply small_of_injective_of_exists.{0} (fun f : X ⟶ Q.obj F => L.map f)
    (g := fun a : L.obj E ⟶ L.obj F => L.map q ≫ a ≫ L.map (η.app F))
  · intro a b e
    exact (cancel_mono _).mp ((cancel_epi _).mp e)
  · intro a
    exact (JointGeometry.StableModels.cwOmegaMaps X _ hX (h F).1).1 _

variable [p : Preadditive H] {B : BU} {M : Realization B} {E : Exhaustion B} {S : H ≌ H}
  {z : ControlFamily M E S} {P : Base B} {i : ℕ} {r : Ordinal.{1}}

/-- Before the first empty round there must be a strict loss at some
node at every successor, even if that node varies with the round. -/
lemma First.loss (h : First z P i r) (s : Ordinal.{1}) (hs : s < r) :
    ∃ j x, viable (baseErrors z P) s j x ∧ ¬ viable (baseErrors z P) (Order.succ s) j x := by
  by_contra! e
  have up (t : Ordinal.{1}) : ∀ j x, viable (baseErrors z P) s j x →
      viable (baseErrors z P) t j x := by
    induction t using WellFoundedLT.induction with
    | ind t ih =>
      intro j x hx
      obtain ⟨y,hy,ht⟩ := (viable_next _).mp (e j x hx)
      rw [viable]
      exact fun l hl => ⟨y,hy,ih l hl _ _ ht⟩
  obtain ⟨x,hx⟩ := h.earlier s hs P h.connected i
  exact h.empty x (up r i x hx)

theorem First.small (h : First z P i r) : Small.{0} (Set.Iio r) := by
  let N := Node M E S P
  have inst (n : ℕ) : Small.{0} (N n) := hom_small _ _
  choose j x hx hy using fun t : Set.Iio r => h.loss t.val t.property
  let f (t : Set.Iio r) : Σ n, N n := ⟨j t,x t⟩
  have ne {s t : Set.Iio r} (e : s < t) : f s ≠ f t := by
    intro eq
    have a : (fun b : Σ n, N n => viable (baseErrors z P) t.val b.1 b.2) (f s) :=
      eq.symm ▸ (show (fun b : Σ n, N n => viable (baseErrors z P) t.val b.1 b.2) (f t) from hx t)
    exact hy s (restrict _ (Order.succ_le_of_lt e) a)
  apply small_of_injective (f := f)
  intro s t e
  exact le_antisymm (le_of_not_gt fun l => ne l e.symm) (le_of_not_gt fun l => ne l e)

section Exact
variable {U V : H}

lemma cokernel_test (u : U ⟶ V) :
    ∃ (W : H) (q : V ⟶ W), ∀ (Z : H) (x : V ⟶ Z),
      u ≫ x = 0 ↔ ∃ y, q ≫ y = x := by
  obtain ⟨X,Y,f,s,t,ef⟩ := Triangles.strictRepresentative u
  refine ⟨_,t.hom ≫ L.map (convenientCofiberInclusion f),?_⟩
  intro Z x
  have eq := ((Triangles.exactness p f).1 Z).1 (t.inv ≫ x)
  change L.map f ≫ t.inv ≫ x = 0 ↔ ∃ y, L.map (convenientCofiberInclusion f) ≫ y = t.inv ≫ x at eq
  rw [ef,Category.assoc,Category.assoc,Iso.hom_inv_id_assoc] at eq
  constructor
  · intro e
    obtain ⟨y,hy⟩ := eq.mp (by rw [e,comp_zero])
    exact ⟨y,by rw [Category.assoc,hy,Iso.hom_inv_id_assoc]⟩
  · rintro ⟨y,rfl⟩
    apply (cancel_epi s.hom).mp
    rw [comp_zero]
    exact eq.mpr ⟨y,by rw [Category.assoc,Iso.inv_hom_id_assoc]⟩

open JointGeometry.StableExact.Specs
lemma kernel_test (u : U ⟶ V) :
    ∃ (K : H) (d : K ⟶ U), ∀ (Z : H) (x : U ⟶ Z),
      d ≫ x = 0 ↔ ∃ y, u ≫ y = x := by
  obtain ⟨e,⟨α⟩,_⟩ := Triangles.suspensionEquivalence.{0}
  obtain ⟨X,Y,f,a,b,ef⟩ := Triangles.strictRepresentative (e.inverse.map u)
  let s : L.obj (convenientSuspension X) ≅ U :=
    α.app X ≪≫ e.functor.mapIso a ≪≫ e.counitIso.app U
  let t : V ≅ L.obj (convenientSuspension Y) :=
    (e.counitIso.app V).symm ≪≫ e.functor.mapIso b ≪≫ (α.app Y).symm
  have et : L.map (convenientSuspendedMap f) = s.hom ≫ u ≫ t.hom := by
    have en : L.map (convenientSuspendedMap f) ≫ α.hom.app Y =
        α.hom.app X ≫ e.functor.map (L.map f) := α.hom.naturality f
    apply (cancel_mono (α.hom.app Y)).mp
    have h : (e.counitIso.app U).hom ≫ u ≫ (e.counitIso.app V).inv =
        e.functor.map (e.inverse.map u) := by
      have n : e.functor.map (e.inverse.map u) ≫ (e.counitIso.app V).hom = (e.counitIso.app U).hom ≫ u := e.counitIso.hom.naturality u
      rw [← Category.assoc,← n,Category.assoc,Iso.hom_inv_id,Category.comp_id]
    dsimp only [s,t,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom]
    erw [en,ef,Functor.map_comp,Functor.map_comp]
    simp only [Category.assoc]
    erw [Iso.inv_hom_id (α.app Y),Category.comp_id,← h]
    simp only [Category.assoc]
    rfl
  refine ⟨_,L.map (convenientBoundary f) ≫ s.hom,?_⟩
  intro Z x
  have eq := ((Triangles.exactness p f).2.2 Z).1 (s.hom ≫ x)
  change L.map (convenientBoundary f) ≫ s.hom ≫ x = 0 ↔
    ∃ y, L.map (convenientSuspendedMap f) ≫ y = s.hom ≫ x at eq
  rw [Category.assoc,eq,et]
  constructor
  · rintro ⟨y,hy⟩
    rw [Category.assoc,Category.assoc] at hy
    exact ⟨t.hom ≫ y,(cancel_epi s.hom).mp hy⟩
  · rintro ⟨y,rfl⟩
    exact ⟨t.inv ≫ y,by rw [Category.assoc,Category.assoc,Iso.hom_inv_id_assoc]⟩

omit p in
lemma sum_exists {J : Type} (F : J → H) :
    ∃ (T : H) (a : ∀ j, F j ⟶ T), Nonempty (IsColimit (Cofan.mk T a)) := by
  choose X hX using fun j : J =>
    (Localization.Construction.objEquiv convenientStableEquivalence).surjective (F j)
  have e : F = fun j => L.obj (X j) := funext fun j => (hX j).symm
  rw [e]
  obtain ⟨_,_,_,_,b,_,hb⟩ := Compactness.derivedWedge X
  exact ⟨_,b,hb⟩

end Exact

variable (A : Index ⥤ H)

theorem homogeneous_test (s : Ordinal.{1}) (hs : Small.{0} (Set.Iio s)) (j : ℕ) :
    ∃ (K : H) (d : K ⟶ A.obj ⟨j⟩), ∀ (Z : H) (x : A.obj ⟨j⟩ ⟶ Z),
      x ∈ homogeneous A Z s j ↔ d ≫ x = 0 := by
  induction s using WellFoundedLT.induction generalizing j with
  | ind s ih =>
    let J := Shrink.{0} (Set.Iio s)
    let e : J ≃ Set.Iio s := (equivShrink _).symm
    have one (k : J) : ∃ (K : H) (d : K ⟶ A.obj ⟨j⟩), ∀ (Z : H) (x : A.obj ⟨j⟩ ⟶ Z),
        (∃ y, prev (A := A) (Z := Z) (fun _ => 0) j y = x ∧
          y ∈ homogeneous A Z (e k).val (j+1)) ↔ d ≫ x = 0 := by
      have hsmall : Small.{0} (Set.Iio (e k).val) :=
        small_subset (Set.Iio_subset_Iio (e k).property.le)
      obtain ⟨W,w,hw⟩ := ih _ (e k).property hsmall (j+1)
      obtain ⟨T,q,hq⟩ := cokernel_test w
      obtain ⟨K,d,hd⟩ := kernel_test (transition A (Nat.le_succ j) ≫ q)
      refine ⟨K,d,?_⟩
      intro Z x
      simp only [prev_eq,zero_add,hw,hq,hd]
      constructor
      · rintro ⟨y,ey,b,rfl⟩
        exact ⟨b,by rw [Category.assoc]; exact ey⟩
      · rintro ⟨b,rfl⟩
        exact ⟨_,(Category.assoc _ _ _).symm,b,rfl⟩
    choose K d hd using one
    obtain ⟨T,a,⟨ha⟩⟩ := sum_exists K
    let l := Cofan.IsColimit.desc ha d
    have hl (k : J) : a k ≫ l = d k := Cofan.IsColimit.fac ha d k
    refine ⟨T,l,?_⟩
    intro Z x
    change viable (A := A) (Z := Z) (fun _ => 0) s j x ↔ _
    rw [viable]
    constructor
    · intro h
      apply Cofan.IsColimit.hom_ext ha
      intro k
      change a k ≫ l ≫ x = a k ≫ 0
      rw [← Category.assoc,hl,comp_zero]
      exact (hd k Z x).mp (h _ (e k).property)
    · intro h u hu
      obtain ⟨k,hk⟩ := e.surjective ⟨u,hu⟩
      have v := (hd k Z x).mpr (by rw [← hl,Category.assoc,h,comp_zero])
      rw [hk] at v
      exact v


/-- Represent the simultaneous affine equations for all smaller rounds
by one map. Its weak kernel detects solvability in every target. -/
lemma First.test (h : First z P i r) (hn : Extension.NaturalControl S z)
    (w : M.Invariance) (R : Base B) (j : ℕ) :
    ∃ (W : H) (o : W ⟶ M.T R), ∀ (Z : H) (v : M.T R ⟶ Z),
      o ≫ v = 0 ↔ ∃ x, viable (errors z R v) r j x := by
  letI := h.small
  let J := Shrink.{0} (Set.Iio r)
  let e : J ≃ Set.Iio r := (equivShrink _).symm
  let D := domain M E S R
  choose y hy using fun k : J => h.all_earlier hn w (e k).property R j
  choose K d hd using fun k : J => homogeneous_test D (e k).val
    (small_subset (Set.Iio_subset_Iio (e k).property.le)) j
  obtain ⟨T,a,⟨ha⟩⟩ := sum_exists K
  let l := Cofan.IsColimit.desc ha d
  let b := Cofan.IsColimit.desc ha (fun k => d k ≫ y k)
  have hl (k : J) : a k ≫ l = d k := Cofan.IsColimit.fac ha d k
  have hb (k : J) : a k ≫ b = d k ≫ y k :=
    Cofan.IsColimit.fac ha (fun t => d t ≫ y t) k
  obtain ⟨W,u,hu⟩ := kernel_test l
  refine ⟨W,u ≫ b,?_⟩
  intro Z v
  have post (k : J) : viable (errors z R v) (e k).val j (y k ≫ v) := by
    refine map (baseErrors z R) (errors z R v) (fun _ t => t ≫ v) ?_ _ j (hy k)
    intro n t
    simp only [prev_eq,baseErrors,errors,Preadditive.add_comp,Category.assoc,Category.id_comp]
  rw [Category.assoc,hu]
  constructor
  · rintro ⟨x,hx⟩
    have earlier (k : J) : viable (errors z R v) (e k).val j x := by
      have eq : d k ≫ y k ≫ v = d k ≫ x := by
        rw [← Category.assoc,← hb,Category.assoc,← hx,← Category.assoc,hl]
      have diff := (hd k Z (y k ≫ v - x)).mpr
        (by rw [Preadditive.comp_sub,eq,sub_self])
      simpa only [sub_sub_cancel] using translate _ (post k) diff
    refine ⟨x,?_⟩
    rw [viable]
    intro s hs
    obtain ⟨k,hk⟩ := e.surjective ⟨Order.succ s,h.later s hs⟩
    have hxk := earlier k
    rw [hk] at hxk
    exact (viable_next _).mp hxk
  · rintro ⟨x,hx⟩
    refine ⟨x,Cofan.IsColimit.hom_ext ha _ _ ?_⟩
    intro k
    change a k ≫ l ≫ x = a k ≫ b ≫ v
    rw [← Category.assoc,hl,← Category.assoc (a k),hb,Category.assoc]
    have eq := (hd k Z _).mp (subtract _ (restrict _ (e k).property.le hx) (post k))
    rwa [Preadditive.comp_sub,sub_eq_zero] at eq

omit p in
/-- The construction works for arbitrary controlled values. -/
theorem First.universalObstructions : obstructionSpec := by
  intro B M w E p S α z v hz hn P i r h
  choose W o ho using h.test hn w
  have factor (R : Base B) (j : ℕ) : ∃ b, b ≫ (v R - 𝟙 _) = o R j := by
    apply Comparison.factor_of_tests
    intro Z t ht
    rw [Preadditive.sub_comp,Category.id_comp,sub_eq_zero] at ht
    obtain ⟨x,hx⟩ := (hz R Z t).mp ht
    exact (ho R j Z t).mpr ⟨_,from_solution (errors z R t) x hx r j⟩
  refine ⟨W,o,ho,?_,factor,?_,?_,?_⟩
  · intro R j
    apply Comparison.factor_of_tests
    intro Z t ht
    have a : viable (errors z R (0 : M.T R ⟶ Z)) r j 0 := by
      apply from_solution _ 0
      rw [map_zero]
      funext k
      simp only [errors,comp_zero,Pi.zero_apply]
    exact (ho R j Z t).mpr ⟨_,h.transfer hn w (b := t) (by rw [comp_zero,ht]) a⟩
  · intro R j X hX x
    obtain ⟨b,hb⟩ := factor R j
    obtain ⟨k,hk,_,hc⟩ := Comparison.lift_control_for hz α R
    rw [← hb,← hk,← Category.assoc,← Category.assoc,hc X hX,zero_comp]
  · intro j hij he
    obtain ⟨x,hx⟩ := (ho P j _ (𝟙 _)).mp (by rw [Category.comp_id,he])
    exact (h.advance hij).empty x hx
  · intro R Q u j
    apply Comparison.factor_of_tests
    intro Z t ht
    obtain ⟨x,hx⟩ := (ho Q j Z t).mp ht
    rw [Category.assoc]
    exact (ho R j Z _).mpr (pull hn u t hx)

omit p in
/-- Specialize to the exhaustion and operation of IntervalConclusion. -/
theorem First.obstructions :
  ∀ {B : BU} (F : BottSystem B) (M : Realization B) (w₀ : M.Invariance),
    let C := construction F M w₀
    ∀ (a : Operation M C.exhaustion) [Preadditive H] (S : H ≌ H)
      (_α : suspensionFunctor ⋙ L ≅ L ⋙ S.functor) (z : ControlFamily M C.exhaustion S),
      ControlTests C.day a S z → Extension.NaturalControl S z →
      IntervalTests M C.exhaustion S z →
      ∀ G : Exhaustion B, (∀ i, C.exhaustion.sets i ⊆ G.sets i) →
      (∀ Q : Base B, ConnectedTest Q → ∀ i, PathConnectedSpace (part G Q i).X) →
    ∀ (P : Base B) (i : ℕ) (r : Ordinal.{1}), First z P i r →
    ∃ (W : Base B → ℕ → H) (o : ∀ R j, W R j ⟶ M.T R),
      (∀ R j (Z : H) (t : M.T R ⟶ Z), o R j ≫ t = 0 ↔ ∃ x, viable (errors z R t) r j x) ∧
      (∀ R j, ∃ b, b ≫ M.arrow (inc C.exhaustion R ⟨j⟩) = o R j) ∧
      (∀ R j, ∃ b, b ≫ (value C.day a R - 𝟙 _) = o R j) ∧
      (∀ R j (X : H), CompactSpec.Compact X → ∀ x : X ⟶ W R j, x ≫ o R j = 0) ∧
      (∀ j, i ≤ j → o P j ≠ 0) ∧
      (∀ R Q (u : Over R Q) j, ∃ b, b ≫ o Q j = o R j ≫ M.arrow u) := by
  intro B F M w C a p S α z hz hn _ G _ _ P i r h
  exact First.universalObstructions M w C.exhaustion S α z (value C.day a) hz hn P i r h

end IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized.Interval.Rank
