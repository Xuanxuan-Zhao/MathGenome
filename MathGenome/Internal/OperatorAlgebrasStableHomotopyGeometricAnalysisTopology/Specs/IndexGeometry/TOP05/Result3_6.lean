import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_A1

noncomputable section
open JointGeometry.Spectra.Specs CategoryTheory
open scoped unitInterval OnePoint
namespace IndexGeometry.TOP05.PeriodicTheory
open BundleKSpec (reduced suspended reducedKU pairSpace rankAt)
open Products ProductSpec RelativeSequence PeriodicSpec
set_option maxHeartbeats 1200000

abbrev B := BasedSpace.{0}
abbrev Nice (X : B) := CompactSpace X ∧ T2Space X
abbrev G (n : ℕ) (X : B) := reduced ℂ (suspended n X)
abbrev H (q : ℤ) (X : B) := reducedKU q X
def Valid (q : ℤ) (n : ℕ) := (q + n) % 2 = 0

def sm {X Y : B} (f : BasedMap X Y) : ∀ n, BasedMap (suspended n X) (suspended n Y)
  | 0 => f
  | n+1 => sm (suspMap f) n

/-- The positive Hopf class in the oriented square model. -/
def BottStep (t : Binary.{0}) (X : B) [CompactSpace X] [T2Space X]
    (e : G 0 X ≃+ G 2 X) : Prop :=
  let P := BottProductSpec.wedge X.point
  ∃ a : suspended 2 X ≃ₜ space P,
    a (suspended 2 X).point = (space P).point ∧
    (∀ s u x, a (suspMk _ s (suspMk X u x)) =
      GluingSpec.collapse P.sub P.closed (x,ConnectiveSpec.square s u)) ∧
    ∀ (p : BundleKSpec.Group ℂ (space P) →+ BundleKSpec.Group ℂ (suspended 2 X))
      l r (k : BundleKSpec.Group ℂ (space P) →+ BundleKSpec.Group ℂ (X × BottSpec.S2)),
      (∀ E, p (BundleKSpec.ofBundle E) = BundleKSpec.ofBundle (E.pullback (⟨a,a.continuous⟩ : C(suspended 2 X,space P)))) →
      BundleGroup.Pulls (ContinuousMap.fst : C(X × BottSpec.S2,X)) l →
      BundleGroup.Pulls (ContinuousMap.snd : C(X × BottSpec.S2,BottSpec.S2)) r →
      (∀ E, k (BundleKSpec.ofBundle E) = BundleKSpec.ofBundle (E.pullback (GluingSpec.collapse P.sub P.closed))) →
      ∀ z : G 0 X, ∃ w : reduced ℂ (space P),
        (e z).val = p w.val ∧ k w.val = t _ (l z.val) (r BottSpec.beta)

abbrev Raise := ∀ (X : B), Nice X → ∀ n, G n X ≃+ G (n+2) X
abbrev Chart := ∀ (X : B), Nice X → ∀ q n, Valid q n → G n X ≃+ H q X
abbrev Pulls := ∀ (q : ℤ) {X Y : B}, Nice X → Nice Y → BasedMap X Y → H q Y →+ H q X
abbrev Shift := ∀ (q : ℤ) (X : B), Nice X → H q X ≃+ H (q+1) (suspension X)

structure Extension (t : Binary.{0}) (b : Raise) (c : Chart) (p : Pulls) (s : Shift) : Prop where
  susp : ∀ X, Nice X → Nice (suspension X)
  bott : ∀ (X : B) [h : CompactSpace X] [k : T2Space X], BottStep t X (b X ⟨h,k⟩ 0)
  iter : ∀ X h k n, b X h (n+1) = b (suspension X) k n
  norm : ∀ X h (q : ℤ) v, c X h q q.natAbs v = AddEquiv.refl _
  transition : ∀ X h q n v w z, c X h q (n+2) w (b X h n z) = c X h q n v z
  pull : ∀ q {X Y} h k (f : BasedMap X Y) n (v : Valid q n),
    ∃ r, Induced (sm f n) r ∧ ∀ z, p q h k f (c Y k q n v z) = c X h q n v (r z)
  shift : ∀ q X h k n v w z, s q X h (c X h q (n+1) v z) =
    c (suspension X) k (q+1) n w z
  identity : ∀ q X h z, p q h h (.id X) z = z
  comp : ∀ q {X Y Z} h k l (f : BasedMap X Y) (g : BasedMap Y Z) z,
    p q h l (g.comp f) z = p q h k f (p q k l g z)
  homotopy : ∀ q {X Y} h k (f g : BasedMap X Y),
    f.hom.HomotopicRel g.hom {X.point} → p q h k f = p q h k g
  excision : ∀ q {X Y} h k (f : BasedMap X Y), IsHomeomorph f.hom →
    Function.Bijective (p q h k f)
  wedge : ∀ q {J : Type} [Finite J] (X : J → B), (∀ i, FiniteBased (X i)) →
    FiniteBased (wedgeSpace X) → ∀ h (k : ∀ i, Nice (X i)),
    Function.Bijective (fun z => fun i => p q (k i) h (wedgeInclusion X i) z)

def Exact {A D E : Type 1} [AddCommGroup A] [AddCommGroup D] [AddCommGroup E]
    (f : A →+ D) (g : D →+ E) : Prop := ∀ x, g x = 0 ↔ ∃ y, f y = x

def Pairs (p : Pulls) (s : Shift) : Prop :=
  ∀ (T : Type) [TopologicalSpace T] [T2Space T] [CompactSpace T] [P202.Cellular.CWStructure T]
    (A : P202.Cellular.Subcomplex T) (h : IsClosed A.carrier),
    let i := incl A.carrier
    let j := extend (GluingSpec.collapse A.carrier h)
    ∃ (r : BasedMap (pairSpace A.carrier h) (mappingCone i))
      (a : BasedMap (mappingCone i) (pairSpace A.carrier h)), ∃ b,
      a.comp (coneInclusion i) = j ∧ (∀ t x, a (coneCylinder i (t,x)) = (pairSpace A.carrier h).point) ∧
      CofiberSpec.cls (a.comp r) = CofiberSpec.cls (.id _) ∧
      CofiberSpec.cls (r.comp a) = CofiberSpec.cls (.id _) ∧ CofiberSpec.Boundary i b ∧
      ∃ ha hx hy hs, ∀ q,
        let d := (p (q+1) hy hs (b.comp r)).comp (s q _ ha).toAddMonoidHom
        Exact (p q hx hy j) (p q ha hx i) ∧ Exact (p q ha hx i) d ∧ Exact d (p (q+1) hx hy j)

abbrev PairNice := ∀ P : Pair.{0}, Nice (space P)
abbrev Exterior := ∀ (P Q : Pair.{0}) (q r : ℤ), H q (space P) → H r (space Q) → H (q+r) (space (prod P Q))

def ExteriorLaw (c : Chart) (h : PairNice) (e : Compare.{0}) (r : ProductSpec.Pull.{0}) (m : Product.{0}) : Prop :=
  ∃ a : Exterior,
    ∀ P Q q u i j (v : Valid q i) (w : Valid u j) (l : Valid (q+u) (i+j)) x y,
      sign i j = (-1 : ℤ)^(q*u).natAbs ∧
      a P Q q u (c _ (h P) q i v x) (c _ (h Q) u j w y) =
        c _ (h (prod P Q)) _ _ l (Products.ext e r m P Q i j x y)

abbrev S0 := pointed Unit
def Spheres (b : Raise) : Prop :=
  ∃ h : Nice S0, ∃ e : ∀ j : ℕ, ℤ ≃+ G (2*j) S0,
    (∀ z, rankAt ℂ (Sum.inl () : S0) (e 0 z).val = z) ∧
    (∀ j z, e (j+1) z = b S0 h (2*j) (e j z)) ∧
    ∀ j : ℕ, Subsingleton (G (2*j+1) S0)

open CentralSpec.Periodic TriangleSpec
def Natural {K : Connective} {U : Inversion K} (W : Bridge U) : Prop :=
  ∃ e : ∀ X : B, FiniteBased X → G 0 X ≃ Spaces.Classes X (target W),
    (∀ X h, Identifies W X (e X h)) ∧
    ∀ {X Y : B} h k (f : BasedMap X Y) r, Induced f r →
      ∀ z, e X h (r z) = CofiberSpec.pull f _ (e Y k z)

def Realized (t : Binary.{0}) : Prop :=
  ∃ p : Preadditive CentralSpec.Periodic.Cat, letI := p
    ∃ (K : Connective) (U : Inversion K) (cl : Classes) (P : Period)
      (y : StageCube K.Y 2 2) (f : Fourth.obj K.Y ⟶ Second.obj K.Y)
      (a : L.obj K.Y ⟶ P.R.functor.obj (L.obj K.Y))
      (F : Idx ⥤ CentralSpec.Periodic.Cat) (w : ∀ i, F.obj i ⟶ L.obj U.Z) (B₀ : Bridge U),
      Canonical cl ∧ Bott (K := K) P cl y f a ∧ U.f = K.b ∧ Laurent U cl 1 ∧
      CentralSpec.Periodic.Comparison P U cl 1 y f a F w ∧
      ConnectiveSpec.External K.a K.v K.m.toPairing K.B t ∧ Natural B₀ ∧ Degrees B₀ ∧ Regrading U.Z ∧ Groups U.Z ∧
      ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [P202.Cellular.CWStructure X]
        (A : P202.Cellular.Subcomplex X) (h : IsClosed A.carrier), FiniteBased (pairSpace A.carrier h)

abbrev Internal := ∀ (P : Pair.{0}) (q r : ℤ), H q (space P) → H r (space P) → H (q+r) (space P)

def Coefficients (c : Chart) (h : PairNice) (d : Internal) : Prop :=
  let P := absolute Unit
  (∀ q, ¬Even q → Subsingleton (H q (space P))) ∧
  ∃ a : ∀ q, Even q → ℤ ≃+ H q (space P),
    (∀ q u hq hu z w, d P q u (a q hq z) (a u hu w) = a (q+u) (hq.add hu) (z*w)) ∧
    (∀ q hq z, a q hq z = c _ (h P) q 0 (by obtain ⟨m,rfl⟩ := hq; unfold Valid; omega)
      (a 0 Even.zero z)) ∧
    rankAt ℂ (GluingSpec.collapse P.sub P.closed ()) (a 0 Even.zero 1).val = 1

def PairMaps (p : Pulls) (h : PairNice) (e : Compare.{0}) (r : ProductSpec.Pull.{0}) : Prop :=
  ∀ P Q (f : C(P.space,Q.space)) (l : Set.MapsTo f P.sub Q.sub),
    ∃ g : BasedMap (space P) (space Q),
      (∀ x, g (GluingSpec.collapse P.sub P.closed x) = GluingSpec.collapse Q.sub Q.closed (f x)) ∧
      (∀ q x, p q (h P) (h Q) g x = Products.pull e r P Q q.natAbs f l x) ∧
      (Set.BijOn f P.subᶜ Q.subᶜ → IsHomeomorph g.hom ∧ ∀ q, Function.Bijective (p q (h P) (h Q) g))

def RingExtension (t : Binary.{0}) (c : Chart) (p : Pulls) : Prop :=
  ∃ (h : PairNice) (e : Compare.{0}) (r : ProductSpec.Pull.{0}) (m : Product.{0}) (d : Internal),
    Laws m r ∧ Graded e r m t ∧ ExteriorLaw c h e r m ∧ PairMaps p h e r ∧ Coefficients c h d ∧
    ∀ P q u i j (v : Valid q i) (w : Valid u j) (l : Valid (q+u) (i+j)) x y,
      d P q u (c _ (h P) q i v x) (c _ (h P) u j w y) =
        c _ (h P) _ _ l (Products.cup e r m P i j x y)

def Periodic (c : Chart) (p : Pulls) (s : Shift) : Prop :=
  ∃ a : ∀ q X, Nice X → H q X ≃+ H (q-2) X,
    (∀ q X h n v w z, a q X h (c X h q n v z) = c X h (q-2) n w z) ∧
    (∀ q {X Y} h k (f : BasedMap X Y) z, a q X h (p q h k f z) = p (q-2) h k f (a q Y k z)) ∧
    ∀ q {X Y} h k l m (f : BasedMap X Y) z,
      s q X h (p q h k f z) = p (q+1) l m (suspMap f) (s q Y k z)

def result : Prop :=
  ∃ t b c p s, TensorRing t ∧ Extension t b c p s ∧ Pairs p s ∧
    Spheres b ∧ Realized t ∧ RingExtension t c p ∧ Periodic c p s

namespace GradedComparison
open OrthogonalSpec (Seq)
open JointGeometry.StableModels.Specs (suspensionSpectrumExtension)
open ConnectedLiftSpec (post)
open CofiberSpec (cls)
abbrev C := CentralSpec.Periodic.Cat
abbrev sc {X : B} (h : IsCGWH X) := suspension_isCGWH X h
abbrev fm {X Y : B} (h : IsCGWH X) (k : IsCGWH Y) (f : BasedMap X Y) :=
  freeMap (X := ⟨X,h⟩) (Y := ⟨Y,k⟩) f

/-- A single stable suspension convention for all the degrees. -/
structure Coordinates where
  E : C ≌ C
  src : CentralSpec.Periodic.S ⋙ L ≅ L ⋙ E.functor
  tgt : T ⋙ L ≅ L ⋙ E.functor
  next : ∀ Z q, T.obj (convenientShift q Z) = convenientShift (q+1) Z
  free : ∀ X h, Free (suspension X) (sc h) ≅ CentralSpec.Periodic.S.obj (Free X h)
  orientation : ∀ X h x, (free X h).hom.hom.level 0 x = x

/-- On suspension spectra the comparison is the canonical extension
of the identity of the suspended space at level zero. -/
def FreeOrientation (D : Coordinates) : Prop :=
  ∀ X h,
    L.map (D.free X h).hom ≫ (D.src.app (Free X h)).hom =
      L.map (show Free (suspension X) (sc h) ⟶ T.obj (Free X h) from
        ⟨suspensionSpectrumExtension (.id _)⟩) ≫ (D.tgt.app (Free X h)).hom

def advance (D : Coordinates) (Z : Seq.{0}) (q : ℤ) {X : B} (h : IsCGWH X)
    (a : Maps Z X h q) : Maps Z (suspension X) (sc h) (q+1) :=
  L.map (D.free X h).hom ≫ (D.src.app (Free X h)).hom ≫ D.E.functor.map a ≫
    ((D.tgt.app (convenientShift q Z)).symm ≪≫ L.mapIso (eqToIso (D.next Z q))).hom

def two (D : Coordinates) (Z : Seq.{0}) :
    L.obj (Second.obj Z) ≅ D.E.functor.obj (D.E.functor.obj (L.obj Z)) :=
  D.tgt.app (T.obj Z) ≪≫ D.E.functor.mapIso (D.tgt.app Z)

def unshift (D : Coordinates) (Z : Seq.{0}) :
    L.obj (Second.obj Z) ≅ L.obj (CentralSpec.Periodic.S.obj (CentralSpec.Periodic.S.obj Z)) :=
  two D Z ≪≫ (D.E.functor.mapIso (D.src.app Z)).symm ≪≫
    (D.src.app (CentralSpec.Periodic.S.obj Z)).symm

/-- A level-two cube is written with the two level coordinates last,
in order of attachment (ConnectiveSpec.Lift). The iterated forward
shift reads the newest attachment first. -/
def reverseTwo (Z : Seq.{0}) :
    CentralSpec.Periodic.S.obj (CentralSpec.Periodic.S.obj Z) ⟶
    CentralSpec.Periodic.S.obj (CentralSpec.Periodic.S.obj Z) :=
  ⟨{ level := fun i =>
       (JointGeometry.StableModels.Specs.suspendedSpectrum
         (suspensionSpectrum (Z.obj.stage i))).structureMap 0
     commute := by
       intro i t x
       refine Quot.inductionOn x ?_
       rintro ⟨s,y⟩
       exact Quot.inductionOn y fun _ => rfl }⟩

def reverseLevels (Z : Seq.{0}) : Fourth.obj Z ≅ Fourth.obj Z :=
  (CentralSpec.Periodic.S ⋙ CentralSpec.Periodic.S).mapIso
    ⟨reverseTwo Z,reverseTwo Z,by
      apply ObjectProperty.hom_ext
      apply SpectrumMap.ext
      intro i x
      refine Quot.inductionOn x ?_
      rintro ⟨s,y⟩
      exact Quot.inductionOn y fun _ => rfl,by
      apply ObjectProperty.hom_ext
      apply SpectrumMap.ext
      intro i x
      refine Quot.inductionOn x ?_
      rintro ⟨s,y⟩
      exact Quot.inductionOn y fun _ => rfl⟩

/-- Compute the factor after applying R followed by A. In these
coordinates the map is the strict localized multiplication from four
suspensions to two forward shifts, conjugated by the shift comparisons. -/
def factor (D : Coordinates) (Z : Seq.{0}) (P : Period)
    (b : L.obj Z ≅ P.R.functor.obj (L.obj Z)) : L.obj (Second.obj Z) ≅ L.obj Z :=
  (P.R.functor ⋙ P.A.functor).preimageIso (
    (P.β.app (Second.obj Z)).symm ≪≫ two D (Second.obj Z) ≪≫
    D.E.functor.mapIso (D.E.functor.mapIso (unshift D Z)) ≪≫
    (D.E.functor.mapIso (D.src.app (CentralSpec.Periodic.S.obj (CentralSpec.Periodic.S.obj Z)))).symm ≪≫
    (D.src.app (CentralSpec.Periodic.S.obj (CentralSpec.Periodic.S.obj (CentralSpec.Periodic.S.obj Z)))).symm ≪≫
    L.mapIso (reverseLevels Z) ≪≫ P.α.app Z ≪≫ P.A.functor.mapIso b)

def powers (D : Coordinates) (Z : Seq.{0}) (P : Period)
    (b : L.obj Z ≅ P.R.functor.obj (L.obj Z)) :
    ∀ j : ℕ, L.obj (convenientShift (2*j) Z) ≅ L.obj Z
  | 0 => by rw [Nat.cast_zero,mul_zero]; exact Iso.refl _
  | j+1 => by
    let W := convenientShift (2*j) Z
    have eq : Second.obj W = convenientShift (2*((j+1 : ℕ) : ℤ)) Z := by
      change T.obj (T.obj (convenientShift (2*j) Z)) = _
      rw [D.next,D.next]
      congr 1
    exact L.mapIso (eqToIso eq.symm) ≪≫ two D W ≪≫
      D.E.functor.mapIso (D.E.functor.mapIso (powers D Z P b j)) ≪≫ (two D Z).symm ≪≫ factor D Z P b

variable [Preadditive C]
abbrev IsoFamily (Z : Seq.{0}) := ∀ q X, FiniteBased X → ∀ h, H q X ≃+ Maps Z X h q
abbrev Stages (Z : Seq.{0}) := ∀ (q : ℤ) (j n : ℕ), q + n = 2 * (j : ℤ) →
  ∀ X : B, FiniteBased X → ∀ h, G n X ≃+ Maps Z X h q

/-- Unlocalized suspension coordinates, followed by j inverse Bott factors.
The initial comparison fixes the least admissible stage. Spectral
requires the same recursion on the entire chart family. -/
def InitialData {K : Connective} {U : Inversion K} (W : Bridge U) (P : Period)
    (b : L.obj U.Z ≅ P.R.functor.obj (L.obj U.Z)) (R : Stages U.Z)
    (D : Coordinates) (v : Stages U.Z) : Prop :=
    (∀ X hx h, ∃ e : G 0 X ≃ Spaces.Classes X (target W), Identifies W X e ∧
      ∀ a (g : BasedMap X ((W.Q.obj U.Z).obj.stage 0)),
        e a = post (JointGeometry.CWReplacement.Specs.adjoint ((W.Q.obj U.Z).obj.structureMap 0)) X (cls g) →
        v 0 0 0 rfl X hx h a ≫ L.map (W.η.app U.Z) = L.map ⟨suspensionSpectrumExtension g⟩) ∧
    (∀ (j : ℕ) X hx h a, v (2*(j : ℤ)) j 0 (by simp) X hx h a ≫ (powers D U.Z P b j).hom =
      v 0 0 0 rfl X hx h a) ∧
    (∀ q j n e e' X hx hy h a, advance D U.Z q h (v q j (n+1) e X hx h a) =
      v (q+1) j n e' (suspension X) hy (sc h) a) ∧
    ∀ q j n e, j = 0 ∨ n < 2 → ∀ X hx h, R q j n e X hx h = v q j n e X hx h

def Normalized {K : Connective} {U : Inversion K} (W : Bridge U) (P : Period)
    (b : L.obj U.Z ≅ P.R.functor.obj (L.obj U.Z)) (R : Stages U.Z) : Prop :=
  ∃ (D : Coordinates) (v : Stages U.Z),
    InitialData W P b R D v

/-- Quotient by the two based axes. -/
def axis (X : B) [CompactSpace X] [T2Space X] : Pair.{0} :=
  ⟨X,{X.point},isClosed_singleton⟩

def label (P : Pair.{0}) (i : ℕ) (u : (cube P i).space) : suspended i (space P) :=
  insert (space P) i u.1 (GluingSpec.collapse P.sub P.closed u.2)

/-- Before regrading, the signed product is pulled back from a reduced
class on the smash of the two suspended quotients. Its pullback along
the axes collapse is the tensor class paired in PeriodicSpec.Tensor. -/
def SmashLaw (t : Binary.{0}) (e : Compare.{0}) (r : ProductSpec.Pull.{0}) (m : Product.{0}) : Prop :=
  ∀ (P Q : Pair.{0}) (i n : ℕ),
    let X := suspended i (space P)
    let Y := suspended n (space Q)
    ∀ [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y],
    let M := prod (axis X) (axis Y)
    let π := GluingSpec.collapse M.sub M.closed
    ∃ (g : BasedMap (suspended (i+n) (space (prod P Q))) (space M)), ∃ k,
      Induced g k ∧
      (∀ u, g (label (prod P Q) (i+n) u) =
        π (label P i (split P Q i n u).1,label Q n (split P Q i n u).2)) ∧
      ∀ x y, ∃ z : reduced ℂ (space M),
        Products.ext e r m P Q i n x y = sign i n • k z ∧
        ∀ l a (d : BundleKSpec.Group ℂ (space M) →+ BundleKSpec.Group ℂ (X × Y)), BundleGroup.Pulls (ContinuousMap.fst : C(X × Y,X)) l →
          BundleGroup.Pulls (ContinuousMap.snd : C(X × Y,Y)) a →
          (∀ V, d (BundleKSpec.ofBundle V) = BundleKSpec.ofBundle (V.pullback π)) →
          d z.val = t _ (l x.val) (a y.val)

/-- At any common denominator take the stable suspension of the
numerator, restore the denominator, then precompose with the boundary.
In particular j = 0 uses the stable suspension directly. -/
def BoundaryLaw {Z : Seq.{0}} (D : Coordinates) (R : Stages Z) (E : IsoFamily Z)
    (p : Pulls) (s : Shift) : Prop :=
  ∀ q j n w w' (u : ℤ) v v' {X Y : B} hx hs hy h k l o a
    (f : BasedMap Y (suspension X)) z,
    let numerator := (R q j (n+1) w X hx h).symm.trans (R u 0 (n+1) v X hx h)
    let restore := (R (u+1) 0 n v' (suspension X) hs (sc h)).symm.trans
      (R (q+1) j n w' (suspension X) hs (sc h))
    E (q+1) Y hy k (p (q+1) o l f (s q X a z)) =
      L.map (fm k (sc h) f) ≫ restore (advance D Z u h (numerator (E q X hx h z)))

/-- Common-stage formulas in the localized spectrum. The connecting map
uses the same suspension followed by precomposition with the Puppe map. -/
def Operations {Z : Seq.{0}} (R : Stages Z) (E : IsoFamily Z)
    (p : Pulls) (s : Shift) (a : Exterior) (d : Internal)
    (e : Compare.{0}) (r : ProductSpec.Pull.{0}) (m : Product.{0}) : Prop :=
  (∀ q {X Y : B} hx hy h k l o (f : BasedMap X Y) z,
    E q X hx h (p q l o f z) = L.map (fm h k f) ≫ E q Y hy k z) ∧
  (∀ q {X Y : B} (hx : FiniteBased X) (hy : FiniteBased Y) h k (f : BasedMap X Y), IsHomeomorph f.hom →
    Function.Bijective (fun z : Maps Z Y k q => L.map (fm h k f) ≫ z)) ∧
  (∃ u : ∀ q X, FiniteBased X → ∀ h, Maps Z X h q ≃+ Maps Z (suspension X) (sc h) (q+1),
    (∀ q j n w w' X hx hy h z, u q X hx h (R q j (n+1) w X hx h z) =
      R (q+1) j n w' (suspension X) hy (sc h) z) ∧
    ∀ q {X Y : B} hx hy h k l o (f : BasedMap Y (suspension X)) z,
      E (q+1) Y hy k (p (q+1) o l f (s q X (by exact ⟨hx.1,hx.2.some.val.hausdorff⟩) z)) =
        L.map (fm k (sc h) f) ≫ u q X hx h (E q X hx h z)) ∧
  (∃ mul : ∀ P Q q u, FiniteBased (space P) → FiniteBased (space Q) → FiniteBased (space (prod P Q)) → ∀ h k l, Maps Z (space P) h q → Maps Z (space Q) k u →
      Maps Z (space (prod P Q)) l (q+u),
    ∀ P Q q u hx hy hz h k l,
      (∀ x y, E (q+u) _ hz l (a P Q q u x y) =
        mul P Q q u hx hy hz h k l (E q _ hx h x) (E u _ hy k y)) ∧
      ∀ j i w t n v w' x y, mul P Q q u hx hy hz h k l (R q j i w _ hx h x) (R u t n v _ hy k y) =
        R (q+u) (j+t) (i+n) w' _ hz l (Products.ext e r m P Q i n x y)) ∧
  ∃ cup : ∀ P q u, FiniteBased (space P) → ∀ h, Maps Z (space P) h q → Maps Z (space P) h u → Maps Z (space P) h (q+u),
    ∀ P q u hx h,
      (∀ x y, E (q+u) _ hx h (d P q u x y) = cup P q u hx h (E q _ hx h x) (E u _ hx h y)) ∧
      ∀ j i w t n v w' x y, cup P q u hx h (R q j i w _ hx h x) (R u t n v _ hx h y) =
        R (q+u) (j+t) (i+n) w' _ hx h (Products.cup e r m P i n x y)

def Links {Z : Seq.{0}} (c : Chart) (E : IsoFamily Z) (R : Stages Z) : Prop :=
  ∀ q j n w X hx h l v z, R q j n w X hx h z = E q X hx h (c X l q n v z)

/-- On every suspended quotient, the labels paired in Tensor give the
stable maps in the very same charts used by Operations. -/
def Representatives {K : Connective} {U : Inversion K} (W : Bridge U) (R : Stages U.Z) : Prop :=
  ∀ q j n w X hx h, ∃ (hy : FiniteBased (suspended n X)) (k : IsCGWH (suspended n X))
    (f : Maps U.Z X h q ≃+ Maps U.Z (suspended n X) k 0),
    (∀ z, f (R q j n w X hx h z) = R 0 0 0 rfl _ hy k z) ∧
    ∀ z (g : BasedMap (suspended n X) (zeroModel K.Y)), Displays W z g →
      ∃ a : BasedMap (suspended n X) ((W.Q.obj U.Z).obj.stage 0),
        post (JointGeometry.CWReplacement.Specs.adjoint ((W.Q.obj U.Z).obj.structureMap 0)) _ (cls a) =
          post (onZero (W.η.app U.Z)) _ (cls (PeriodicSpec.image U g)) ∧
        f (R q j n w X hx h z) ≫ L.map (W.η.app U.Z) = L.map ⟨suspensionSpectrumExtension a⟩

/-- The actual chart family must satisfy the spectral recursion at every
stage, including both inputs and the output in the graded product laws.
The same Bott isomorphism is obtained from the localized level pairing. -/
def Spectral {K : Connective} {U : Inversion K} (W : Bridge U) (P : Period)
    (b : L.obj U.Z ≅ P.R.functor.obj (L.obj U.Z)) (y : StageCube K.Y 2 2)
    (R : Stages U.Z) (E : IsoFamily U.Z) (p : Pulls) (s : Shift) : Prop :=
  (∃ g : Fourth.obj U.Z ⟶ Second.obj U.Z, Suspended P g b.hom ∧
    ∃ m : PairingOn U.Z, OnCharts U m ∧
      ∀ i t x, g.hom.level i (suspend4 _ t x) = m i 2 x (U.j.hom.level 2 (y t))) ∧
  ∃ D : Coordinates, FreeOrientation D ∧ InitialData W P b R D R ∧
    (∀ q X hx hs h l z, E (q+1) (suspension X) hs (sc h) (s q X l z) =
      advance D U.Z q h (E q X hx h z)) ∧
    ∀ q {X Y : B} hx hy h k l o a (f : BasedMap Y (suspension X)) z,
      E (q+1) Y hy k (p (q+1) o l f (s q X a z)) =
        L.map (fm k (sc h) f) ≫ advance D U.Z q h (E q X hx h z)

def ComparedWith (full : Prop) (t : Binary.{0}) (c : Chart) (p : Pulls) (s : Shift) : Prop :=
  ∃ (h : PairNice) (e : Compare.{0}) (r : ProductSpec.Pull.{0}) (m : Product.{0})
    (a : Exterior) (d : Internal),
    Laws m r ∧ Graded e r m t ∧ PairMaps p h e r ∧ Coefficients c h d ∧
    (∀ P Q q u i j v w l x y, a P Q q u (c _ (h P) q i v x) (c _ (h Q) u j w y) =
      c _ (h (prod P Q)) (q+u) (i+j) l (Products.ext e r m P Q i j x y)) ∧
    (∀ P q u i j v w l x y, d P q u (c _ (h P) q i v x) (c _ (h P) u j w y) =
      c _ (h P) (q+u) (i+j) l (Products.cup e r m P i j x y)) ∧
    SmashLaw t e r m ∧
    ∃ add : Preadditive C, letI := add
      ∃ (K : Connective) (U : Inversion K) (cl : Classes) (P : Period)
        (y : StageCube K.Y 2 2) (f : Fourth.obj K.Y ⟶ Second.obj K.Y)
        (g : L.obj K.Y ⟶ P.R.functor.obj (L.obj K.Y))
        (F : Idx ⥤ C) (w : ∀ i, F.obj i ⟶ L.obj U.Z) (W : Bridge U)
        (b : L.obj U.Z ≅ P.R.functor.obj (L.obj U.Z)) (v : ∀ n, (P.V n).obj (L.obj U.Z) ⟶ L.obj U.Z) (E : IsoFamily U.Z) (R : Stages U.Z),
        Canonical cl ∧ Bott (K := K) P cl y f g ∧ U.f = K.b ∧ Laurent U cl 1 ∧
        CentralSpec.Periodic.Comparison P U cl 1 y f g F w ∧ PeriodicAction P U cl 1 y g b v ∧
        ConnectiveSpec.External K.a K.v K.m.toPairing K.B t ∧ PeriodicSpec.Tensor W t ∧
        Normalized W P b R ∧
        (∃ D v₀, InitialData W P b R D v₀ ∧ BoundaryLaw D R E p s) ∧
        (full → Spectral W P b y R E p s) ∧
        Representatives W R ∧ Links c E R ∧ Operations R E p s a d e r m ∧
        (∀ X : B, FiniteBased X → IsCGWH X ∧ FiniteBased (suspension X)) ∧
        ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [P202.Cellular.CWStructure X]
          (A : P202.Cellular.Subcomplex X) (h : IsClosed A.carrier), FiniteBased (pairSpace A.carrier h)

abbrev Compared := ComparedWith False

def result : Prop :=
  ∃ t b c p s, TensorRing t ∧ Extension t b c p s ∧ Pairs p s ∧
    Spheres b ∧ Realized t ∧ RingExtension t c p ∧ Periodic c p s ∧ Compared t c p s

def fullResult : Prop :=
  ∃ t b c p s, TensorRing t ∧ Extension t b c p s ∧ Pairs p s ∧
    Spheres b ∧ Realized t ∧ RingExtension t c p ∧ Periodic c p s ∧ ComparedWith True t c p s

end GradedComparison
end IndexGeometry.TOP05.PeriodicTheory
