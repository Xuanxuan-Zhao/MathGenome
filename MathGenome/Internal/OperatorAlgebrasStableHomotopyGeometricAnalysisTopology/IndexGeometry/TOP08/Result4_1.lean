import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_1

noncomputable section
namespace IndexGeometry.TOP08.NormalMaps

/- Re-export the canonical structures transparently. In particular the
stable isomorphisms, including the end transports, remain accessible
before passing to the corresponding quotients. -/
abbrev Fundamental := @NormalMapSpec.Fundamental
abbrev Representative := @NormalMapSpec.Representative
abbrev PairMap := @NormalMapSpec.PairMap
abbrev ClosedMap := @NormalMapSpec.ClosedMap
abbrev Patch := @NormalMapSpec.Patch
abbrev Trace := @NormalMapSpec.Trace
abbrev Collar := @NormalMapSpec.Collar
abbrev Bordism := @NormalMapSpec.Bordism
abbrev IdentityTransport := @NormalMapSpec.IdentityTransport
abbrev FixedBordism := @NormalMapSpec.FixedBordism
abbrev Gluing := @NormalMapSpec.Gluing
abbrev bordismSetoid := @NormalMapSpec.bordismSetoid
abbrev FixedClasses := @NormalMapSpec.FixedClasses
abbrev PairBordism := @NormalMapSpec.PairBordism
abbrev PairClasses := @NormalMapSpec.PairClasses
abbrev NormalClasses := @NormalMapSpec.NormalClasses
abbrev MarkedMap := @NormalMapSpec.MarkedMap
abbrev MarkedBordism := @NormalMapSpec.MarkedBordism
abbrev RelativeClasses := @NormalMapSpec.RelativeClasses
abbrev StationarySide := @NormalMapSpec.StationarySide
abbrev FixedRelativeClasses := @NormalMapSpec.FixedRelativeClasses
abbrev FinitePairClasses := @NormalMapSpec.FinitePairClasses

end IndexGeometry.TOP08.NormalMaps

open IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.NormalAtlas
open NormalMapSpec NormalSpec
variable {Y : Type 1} {n d : ℕ} {X : TopCat.{0}} {G : Models Y n X} {a b c : Y}

private theorem continuous_extend : Continuous (@extend d) := by
  apply continuous_pi
  intro i
  by_cases hi : i < d
  · simpa [extend, hi] using (continuous_apply (⟨i,hi⟩ : Fin d) (A := fun _ => ℝ))
  · simp [extend, hi, continuous_const]

private theorem padded {e k : ℕ} (h : d+k = e) (v : V d) :
    extend (resize h (Fin.append v (0 : V k))) = extend v := by
  subst e
  funext i
  by_cases hi : i < d
  · have h' : i < d + k := by omega
    simp only [extend, dite_eq_left hi, dite_eq_left h']
    exact Fin.append_left v (0 : V k) ⟨i,hi⟩
  by_cases h' : i < d + k
  · simp only [extend, dite_eq_right hi, dite_eq_left h']
    let j : Fin k := ⟨i-d, by omega⟩
    have hj : (⟨i,h'⟩ : Fin (d+k)) = Fin.natAdd d j := by
      ext
      simp [j]
      omega
    change Fin.append v (0 : V k) ⟨i,h'⟩ = 0
    rw [hj]
    exact Fin.append_right v (0 : V k) j
  · simp [extend, hi, h']

private theorem collarPoints {A : Oriented X} {T : Trace n A} {t : ℝ}
    (C : Collar T (G.rep a) t) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    points G (.cylinder a) = {p | ∃ u : T.W,
      u.val.1 = t ∧ (extend u.val.2, T.label u) = p} := by
  have hw : |t-t| < C.width := by simpa using C.small.1
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨w,he,hl,_⟩ := C.product t ht hw x
    exact ⟨w, by rw [he], by rw [he,hl]; simp [padded]⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨x,hx⟩ := C.full u (by rwa [hu])
    obtain ⟨w,he,hl,_⟩ := C.product t ht hw x
    have eq : u = w := Subtype.ext (he ▸ by exact Prod.ext hu hx)
    subst w
    exact ⟨x, by rw [hx,hl,padded]⟩

private theorem cylinderCompact (G : Models Y n X) (a : Y) :
    IsCompact (points G (.cylinder a)) := by
  let := (G.rep a).compact
  exact isCompact_range ((continuous_extend.comp (G.rep a).b.regular.2.1.continuous).prodMk
    (G.rep a).f.continuous)

def product (G : Models Y n X) (a : Y) : Realization G a a where
  length := 1
  positive := one_pos
  slices _ := .cylinder a
  left _ _ := rfl
  right _ _ := rfl
  atlas _ := ⟨1,one_pos,.inl ⟨a,fun _ _ => rfl⟩⟩
  stage := ⟨(G.rep a).b.ambient,fun _ => ⟨0, by simp [dimension]⟩⟩
  compact := isCompact_Icc.prod (cylinderCompact G a)

private theorem chartCompact (w : G.piece a b) :
    IsCompact (graph G (chart G w) 1) := by
  let T := (G.geometry w).T
  let : CompactSpace T.W := isCompact_iff_compactSpace.mp T.compact
  let F : T.W → ℝ × Location X := fun u => (u.val.1,extend u.val.2,T.label u)
  have hF : Continuous F := (continuous_subtype_val.fst).prodMk
    ((continuous_extend.comp continuous_subtype_val.snd).prodMk T.label.continuous)
  have E : ∀ t ∈ Set.Icc (0:ℝ) 1, points G (chart G w t) =
      {p | ∃ u : T.W, u.val.1 = t ∧ (extend u.val.2,T.label u) = p} := by
    intro t ht
    unfold chart
    split
    · next h =>
        obtain rfl := le_antisymm h ht.1
        exact collarPoints (G.geometry w).bottom ht
    split
    · next h =>
        obtain rfl := le_antisymm ht.2 h
        exact collarPoints (G.geometry w).top ht
    rfl
  have he : graph G (chart G w) 1 = Set.range F := by
    ext p
    constructor
    · rintro ⟨ht,hp⟩
      rw [E _ ht] at hp
      obtain ⟨u,h1,h2⟩ := hp
      exact ⟨u,Prod.ext h1 h2⟩
    · rintro ⟨u,rfl⟩
      refine ⟨T.slab u, ?_⟩
      rw [E _ (T.slab u)]
      exact ⟨u,rfl,rfl⟩
  rw [he]
  exact isCompact_range hF

def single (w : G.piece a b) : Realization G a b where
  length := 1
  positive := one_pos
  slices := chart G w
  left _ h := ite_eq_left h
  right t h := by simp [chart, h, show ¬ t ≤ 0 by linarith]
  atlas t := ⟨1,one_pos,.inr ⟨a,b,w,t,1,.inl rfl,fun s _ => by
    rw [one_mul, add_sub_cancel]⟩⟩
  stage := by
    refine ⟨(G.geometry w).T.d, fun t => ?_⟩
    unfold chart
    split
    · obtain ⟨k,hk⟩ := (G.geometry w).bottom.evenPad
      exact ⟨k, by simp [dimension, two_mul, ← hk, (G.geometry w).bottom.spatial]⟩
    split
    · obtain ⟨k,hk⟩ := (G.geometry w).top.evenPad
      exact ⟨k, by simp [dimension, two_mul, ← hk, (G.geometry w).top.spatial]⟩
    exact ⟨0,by simp [dimension]⟩
  compact := chartCompact w

private theorem reflectLocal (R : Realization G a b) (t : ℝ) :
    LocalModel G (fun s => R.slices (R.length-s)) t := by
  obtain ⟨δ,hδ,H⟩ := R.atlas (R.length-t)
  have E (s : ℝ) (hs : |s-t| < δ) : |R.length-s-(R.length-t)| < δ := by
    rwa [show R.length-s-(R.length-t) = -(s-t) by ring, abs_neg]
  refine ⟨δ,hδ,?_⟩
  rcases H with ⟨x,hx⟩ | ⟨x,y,w,h,σ,hσ,hw⟩
  · exact .inl ⟨x,fun s hs => hx _ (E s hs)⟩
  · refine .inr ⟨x,y,w,h,-σ,by rcases hσ with rfl|rfl <;> simp,?_⟩
    intro s hs
    dsimp only
    rw [hw _ (E s hs)]
    congr 1
    ring

def reverse (R : Realization G a b) : Realization G b a where
  length := R.length
  positive := R.positive
  slices s := R.slices (R.length-s)
  left _ ht := R.right _ (by linarith)
  right _ ht := R.left _ (by linarith)
  atlas := reflectLocal R
  stage := by
    obtain ⟨D,hD⟩ := R.stage
    exact ⟨D,fun t => hD _⟩
  compact := by
    let F : ℝ × Location X → ℝ × Location X := fun p => (R.length-p.1,p.2)
    have hF : Continuous F := (continuous_const.sub continuous_fst).prodMk continuous_snd
    convert R.compact.image hF using 1
    ext ⟨t,p⟩
    simp only [graph,Set.mem_ofPred_eq,Set.mem_image,Set.mem_Icc,F]
    constructor
    · rintro ⟨⟨h,k⟩,hp⟩
      exact ⟨(R.length-t,p),⟨⟨by dsimp; linarith,by dsimp; linarith⟩,hp⟩, by simp⟩
    · rintro ⟨⟨s,q⟩,⟨⟨h,k⟩,hq⟩,he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      simp only [sub_sub_cancel]
      exact ⟨⟨by linarith,by linarith⟩,hq⟩

/-- Insert a unit product strip. Each of the two original atlases
therefore extends across its cut without a new transition function. -/
def join (R : Realization G a b) (S : Realization G b c) (s : ℝ) :=
  if s ≤ R.length then R.slices s else S.slices (s-(R.length+1))

private theorem joinLeft (R : Realization G a b) (S : Realization G b c)
    (s : ℝ) (hs : s ≤ R.length+1) : join R S s = R.slices s := by
  unfold join
  split
  · rfl
  · rw [R.right s (by linarith),S.left _ (by linarith)]

private theorem joinRight (R : Realization G a b) (S : Realization G b c)
    (s : ℝ) (hs : R.length ≤ s) : join R S s = S.slices (s-(R.length+1)) := by
  unfold join
  split
  · rw [R.right s hs,S.left _ (by linarith)]
  · rfl

private theorem joinAtlas (R : Realization G a b) (S : Realization G b c) (t : ℝ) :
    LocalModel G (join R S) t := by
  by_cases h : t ≤ R.length
  · obtain ⟨δ,hδ,H⟩ := R.atlas t
    refine ⟨min δ 1,lt_min hδ one_pos,?_⟩
    have E (s : ℝ) (hs : |s-t| < min δ 1) : join R S s = R.slices s :=
      joinLeft R S s (by linarith [(abs_lt.mp (lt_min_iff.mp hs).2).2])
    rcases H with ⟨x,hx⟩ | ⟨x,y,w,u,σ,hσ,hw⟩
    · exact .inl ⟨x,fun s hs => (E s hs).trans (hx s (lt_min_iff.mp hs).1)⟩
    · exact .inr ⟨x,y,w,u,σ,hσ,fun s hs => (E s hs).trans (hw s (lt_min_iff.mp hs).1)⟩
  · obtain ⟨δ,hδ,H⟩ := S.atlas (t-(R.length+1))
    refine ⟨min δ (t-R.length),lt_min hδ (by linarith),?_⟩
    have E (s : ℝ) (hs : |s-t| < min δ (t-R.length)) :
        join R S s = S.slices (s-(R.length+1)) :=
      joinRight R S s (by linarith [(abs_lt.mp (lt_min_iff.mp hs).2).1])
    have Hs (s : ℝ) (hs : |s-t| < min δ (t-R.length)) :
        |s-(R.length+1)-(t-(R.length+1))| < δ := by
      rw [sub_sub_sub_cancel_right]
      exact (lt_min_iff.mp hs).1
    rcases H with ⟨x,hx⟩ | ⟨x,y,w,u,σ,hσ,hw⟩
    · exact .inl ⟨x,fun s hs => (E s hs).trans (hx _ (Hs s hs))⟩
    · refine .inr ⟨x,y,w,u,σ,hσ,fun s hs => ?_⟩
      rw [E s hs,hw _ (Hs s hs),sub_sub_sub_cancel_right]

private theorem joinCompact (R : Realization G a b) (S : Realization G b c) :
    IsCompact (graph G (join R S) (R.length+1+S.length)) := by
  let F : ℝ × Location X → ℝ × Location X := fun p => (p.1+(R.length+1),p.2)
  have hF : Continuous F := (continuous_fst.add continuous_const).prodMk continuous_snd
  have hr := R.positive
  have hs := S.positive
  have he : graph G (join R S) (R.length+1+S.length) =
      graph G R.slices R.length ∪
      (Set.Icc R.length (R.length+1) ×ˢ points G (.cylinder b)) ∪
      F '' graph G S.slices S.length := by
    ext ⟨t,p⟩
    simp only [graph,Set.mem_ofPred_eq,Set.mem_image,Set.mem_Icc,Set.mem_union,
      Set.mem_prod,F]
    constructor
    · rintro ⟨⟨ht,hu⟩,hp⟩
      by_cases h : t ≤ R.length
      · rw [joinLeft R S _ (by linarith)] at hp
        exact .inl (.inl ⟨⟨ht,h⟩,hp⟩)
      rw [joinRight R S _ (by linarith)] at hp
      by_cases k : t ≤ R.length+1
      · rw [S.left _ (by linarith)] at hp
        exact .inl (.inr ⟨⟨by linarith,k⟩,hp⟩)
      exact .inr ⟨(t-(R.length+1),p),⟨⟨by dsimp; linarith,by dsimp; linarith⟩,hp⟩,
        by simp⟩
    · rintro ((⟨⟨ht,hu⟩,hp⟩ | ⟨⟨ht,hu⟩,hp⟩) | ⟨⟨s,q⟩,⟨⟨ht,hu⟩,hq⟩,he⟩)
      · rw [joinLeft R S _ (by linarith)]
        exact ⟨⟨ht,by linarith⟩,hp⟩
      · rw [joinLeft R S _ hu,R.right _ ht]
        exact ⟨⟨by linarith,by linarith⟩,hp⟩
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl,rfl⟩ := he
        rw [joinRight R S _ (by linarith),add_sub_cancel_right]
        exact ⟨⟨by linarith,by linarith⟩,hq⟩
  rw [he]
  exact (R.compact.union (isCompact_Icc.prod (cylinderCompact G b))).union
    (S.compact.image hF)

def compose (R : Realization G a b) (S : Realization G b c) : Realization G a c where
  length := R.length+1+S.length
  positive := by linarith [R.positive,S.positive]
  slices := join R S
  left t h := by rw [joinLeft R S _ (by linarith [R.positive]),R.left t h]
  right t h := by rw [joinRight R S _ (by linarith [S.positive]),S.right _ (by linarith)]
  atlas := joinAtlas R S
  stage := by
    obtain ⟨d,hd⟩ := R.stage
    obtain ⟨e,he⟩ := S.stage
    obtain ⟨i,hi⟩ := hd R.length
    obtain ⟨j,hj⟩ := he 0
    rw [R.right _ le_rfl] at hi
    rw [S.left _ le_rfl] at hj
    refine ⟨d+2*j,fun t => ?_⟩
    unfold join
    split
    · obtain ⟨k,hk⟩ := hd t
      exact ⟨k+j,by omega⟩
    · obtain ⟨k,hk⟩ := he (t-(R.length+1))
      exact ⟨k+i,by omega⟩
  compact := joinCompact R S

end IndexGeometry.TOP08.NormalAtlas

namespace IndexGeometry.TOP08.NormalMaps
open NormalMapSpec

theorem realize : realizationType := by
  intro Y n X G a b h
  obtain ⟨w⟩ := h
  induction w with
  | product x => exact ⟨NormalAtlas.product G x⟩
  | single p => exact ⟨NormalAtlas.single p⟩
  | reverse _ ih => exact ih.map NormalAtlas.reverse
  | glue _ _ ih ij =>
    obtain ⟨R⟩ := ih
    obtain ⟨S⟩ := ij
    exact ⟨NormalAtlas.compose R S⟩

theorem ofClassEq {Y : Type 1} {n : ℕ} {X : TopCat.{0}} (G : Models Y n X)
    {a b : Y} (h : Quotient.mk (NormalMapSpec.bordismSetoid G.piece) a = Quotient.mk (NormalMapSpec.bordismSetoid G.piece) b) :
    Nonempty (Realization G a b) :=
  realize G a b (Quotient.exact h)

end IndexGeometry.TOP08.NormalMaps

namespace IndexGeometry.TOP08.NormalAtlas
open NormalMapSpec NormalSpec

private theorem appendTail {d k e : ℕ} (h : d+k = e) (v : V d) (r : ℕ → ℝ) :
    withTail (resize h (Fin.append v (fun i : Fin k => r i.val)))
      (fun i => r (k+i)) = withTail v r := by
  subst e
  funext i
  by_cases hi : i < d
  · have h' : i < d+k := by omega
    simp only [withTail,dite_eq_left hi,dite_eq_left h']
    exact Fin.append_left v (fun i : Fin k => r i.val) ⟨i,hi⟩
  by_cases h' : i < d+k
  · simp only [withTail,dite_eq_left h',dite_eq_right hi]
    let j : Fin k := ⟨i-d,by omega⟩
    have hj : (⟨i,h'⟩ : Fin (d+k)) = Fin.natAdd d j := by
      ext
      simp [j]
      omega
    change Fin.append v (fun i : Fin k => r i.val) ⟨i,h'⟩ = r (i-d)
    rw [hj]
    exact Fin.append_right v (fun i : Fin k => r i.val) j
  · simp only [withTail,dite_eq_right h',dite_eq_right hi]
    congr 1
    omega

theorem matchesCollar {n : ℕ} {X : TopCat.{0}} {A B : Oriented X}
    {T : Trace n A} {R : Representative n B} {t : ℝ}
    (C : Collar T R t) {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1) (hw : |h-t| < C.width)
    (x : R.M) (v : B.bundle.Fiber (R.f x)) (a : V R.b.extra) (r : ℕ → ℝ) :
    Matches C h x v a r (withTail ((R.b.iso x).symm
      (block B R.b.extra (R.f x) (v,a))).val r) := by
  obtain ⟨w,he,hl,hs,H⟩ := C.product h hh hw x
  obtain ⟨u,hu,hv⟩ := H v a (fun i => r i.val)
  refine ⟨w,by rw [he],by rw [he]; simp [padded],hl,hs,u,hu,by rw [hv],?_⟩
  rw [hv]
  exact appendTail C.spatial _ r

end IndexGeometry.TOP08.NormalAtlas

namespace IndexGeometry.TOP08.NormalMaps
open NormalMapSpec

theorem seam : seamType := by
  intro n X A B E T U R t s C K h k hh hc hk hd x v a r
  exact ⟨NormalAtlas.matchesCollar C hh hc x v a r,
    NormalAtlas.matchesCollar K hk hd x v a r⟩

theorem classes : classesType := by
  have H {Y : Type 1} {n : ℕ} {X : TopCat.{0}} (G : Models Y n X) :
      FromEquality G := fun _ _ h => ofClassEq G h
  exact ⟨fun n {_} A => ⟨H (fixedModels n A),H (stationaryModels n A)⟩,
    fun {_} D n z => H (pairModels D n z),fun P n y => H (markedModels P n y)⟩

end IndexGeometry.TOP08.NormalMaps

namespace IndexGeometry.TOP08.NormalMaps
open NormalMapSpec NormalSpec

variable {X : TopCat.{0}} [IsEmpty X] {A : Oriented X} {n : ℕ}

private def emptyTransport (A : Oriented X) (k : ℕ) : StableIso A A :=
  let B := stabilized A k
  let f : B.Hom B := ⟨fun _ => LinearMap.id,
    continuous_iff_continuousAt.mpr fun p => isEmptyElim (B.proj p)⟩
  ⟨k,k,⟨f,f,fun _ _ => rfl,fun _ _ => rfl⟩,fun x => isEmptyElim x⟩

private def emptyTrace (n : ℕ) (A : Oriented X) (k : ℕ) (hk : Even k) : NormalMapSpec.Trace n A where
  d := n + k
  j := k
  size x := isEmptyElim x
  evenRank x := isEmptyElim x
  emptyStage _ := ⟨rfl,hk⟩
  W := ∅
  compact := isCompact_empty
  slab w := isEmptyElim w
  side := ∅
  closedSide := isClosed_empty
  tangent _ := ⊥
  smooth w := isEmptyElim w
  label := ⟨fun w => isEmptyElim w,continuous_iff_continuousAt.mpr fun w => isEmptyElim w⟩
  lift _ := 0
  injective w := isEmptyElim w
  normal w := isEmptyElim w
  continuous := continuous_iff_continuousAt.mpr fun p => isEmptyElim p.2.1.val

private def emptyCollar (R : NormalMapSpec.Representative n A) (t : ℝ) (k : ℕ) (hk : Even k)
    (h : R.b.extra ≤ k) : NormalMapSpec.Collar (emptyTrace n A k hk) R t where
  transport := emptyTransport A k
  pad := k - R.b.extra
  evenPad := by
    obtain ⟨u,hu⟩ := hk
    obtain ⟨v,hv⟩ := (R.emptyStage inferInstance).2
    exact ⟨u-v, by omega⟩
  sourceStage := rfl
  endStage := Nat.add_sub_of_le h
  spatial := by
    change R.b.ambient + (k - R.b.extra) = n + k
    rw [(R.emptyStage inferInstance).1, Nat.add_assoc, Nat.add_sub_of_le h]
  width := 1/4
  small := by norm_num
  full w := False.elim (Set.notMem_empty _ w.property)
  product _ _ _ x := False.elim (IsEmpty.false (R.f x))

theorem emptyBordism : emptyBordismType := by
  intro n X inst A R S r
  let k := R.b.extra + S.b.extra + (r+r)
  have hk : Even k := ((R.emptyStage inst).2.add (S.emptyStage inst).2).add ⟨r,rfl⟩
  let w : NormalMapSpec.FixedBordism R S :=
    { T := emptyTrace n A k hk
      bottom := emptyCollar R 0 k hk (by unfold k; omega)
      top := emptyCollar S 1 k hk (by unfold k; omega)
      initial := ⟨rfl,fun x => isEmptyElim x⟩
      terminal := ⟨rfl,fun x => isEmptyElim x⟩ }
  refine ⟨w,rfl,⟨∅,isOpen_empty,Set.Subset.rfl,fun p hp => False.elim hp⟩,k-r,?_⟩
  change k = r + (k-r) ∧ n+k = n + (r + (k-r)) ∧ Even (r + (k-r))
  rw [Nat.add_sub_of_le (show r ≤ k by unfold k; omega)]
  exact ⟨rfl,rfl,hk⟩

end IndexGeometry.TOP08.NormalMaps
