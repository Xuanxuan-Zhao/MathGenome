import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayProjectionHorns
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayActiveHorn
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayOutputDescent
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayRimTransport
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.Day Mot.SmallCategories Active SSet RimTransport MotMappingCore Invariance Operations
open CategoryTheory.Limits
variable {T A D : SSet.{v}} {l : ℕ}

/-- A path to the image of a lift. The prescribed endpoint on the rim
is strict, even when the equivalence is not a fibration. -/
theorem liftToImage {U V : SSet.{v}} [U.Quasicategory] [V.Quasicategory]
    {f : U ⟶ V} (hf : CategoricalEquivalence f)
    (S : T.Subcomplex) (a : S.toSSet ⟶ (core U).toSSet)
    (b : T ⟶ (core V).toSSet) (H : S.toSSet ⊗ Δ[1] ⟶ (core V).toSSet)
    (s : ι₀ ≫ H = S.ι ≫ b) (t : ι₁ ≫ H = a ≫ Core.induced f) :
    ∃ (d : T ⟶ (core U).toSSet) (K : T ⊗ Δ[1] ⟶ (core V).toSSet),
      S.ι ≫ d = a ∧ (S.ι ▷ Δ[1]) ≫ K = H ∧
      ι₀ ≫ K = b ∧ ι₁ ≫ K = d ≫ Core.induced f := by
  have : (core V).toSSet.KanComplex := MotCategoriesQuasi.coreKan
  obtain ⟨M,m₀,ms,_⟩ := MotKan.prism S (terminal.from (core V).toSSet) 0 b H
    (terminal.from _) (by simp) (by simp) s
  have e : S.ι ≫ ι₁ ≫ M = a ≫ Core.induced f := by
    rw [← ι₁_comp_assoc,ms,t]
  obtain ⟨d,L,da,l₀,l₁,ls⟩ := liftCore hf S a (ι₁ ≫ M) e
  obtain ⟨K,k₀,k₁,ks⟩ := Relative.changeTarget S M L l₁ ls
  exact ⟨d,K,da,ks.trans ms,k₀.trans m₀,k₁.trans l₀⟩

private lemma componentOfBundle [D.Quasicategory]
    {C : Fin l → (T ⟶ space A D)} {B : T ⟶ space A (power D l)}
    (e : B = Core.combine C) (o : Fin l) :
    B ≫ postCore A (entry D l o) = C o := by
  apply ev_ext
  intro m z x
  rw [← ev_run,← ev_run]
  change run (Core.family (((ihom A).map (entry D l o)).app _ (B.app _ z).val)) x = _
  have post (y : (Mapping A (power D l)).obj (Opposite.op m)) :
      Core.family (((ihom A).map (entry D l o)).app _ y) =
        Core.family y ≫ entry D l o := by
    rw [Core.family,← SSet.yonedaEquiv_symm_comp,uncurry_natural_right,Core.family,Category.assoc]
  rw [post,e]
  change run (Core.family (Core.encode (collect fun i => Core.family ((C i).app _ z).val)) ≫ _) _ = _
  rw [Core.family_encode]
  rfl

/-- Fill a common flag cube together with all its terminal projection
cubes. The last cut runs from the composite arrow to the factorization
through the common target. The number of targets may be zero. -/
theorem terminalProjections (E : SymmetricMonoidal.{v}) (l : ℕ) (S : T.Subcomplex)
    (a : S.toSSet ⟶ space A (value E.val l))
    (b : Fin l → (T ⟶ space A (value E.val 1)))
    (H : Fin l → (S.toSSet ⊗ Δ[1] ⟶ space A (value E.val 1)))
    (s : ∀ o, ι₀ ≫ H o = S.ι ≫ b o)
    (t : ∀ o, ι₁ ≫ H o = a ≫ postCore A (projection E.val l o)) :
    ∃ (d : T ⟶ space A (value E.val l))
      (K : Fin l → (T ⊗ Δ[1] ⟶ space A (value E.val 1))),
      S.ι ≫ d = a ∧ ∀ o, (S.ι ▷ Δ[1]) ≫ K o = H o ∧
        ι₀ ≫ K o = b o ∧ ι₁ ≫ K o = d ≫ postCore A (projection E.val l o) := by
  have : (value E.val 1).Quasicategory := Transitions.valueQuasi E 1
  have : (value E.val l).Quasicategory := Transitions.valueQuasi E l
  have : (power (value E.val 1) l).Quasicategory := Core.powerQuasi _ _
  have : (Mapping A (value E.val l)).Quasicategory := exponentials.2 _ _
  have : (Mapping A (power (value E.val 1) l)).Quasicategory := exponentials.2 _ _
  have hs : ι₀ ≫ Core.combine H = S.ι ≫ Core.combine b :=
    by rw [Core.combine_pre, Core.combine_pre]; exact congrArg (Core.combine (A := A) (B := value E.val 1) (T := S.toSSet) (k := l)) (funext s)
  have ht : ι₁ ≫ Core.combine H = a ≫ postCore A (segalMap E.val l) :=
    by rw [Core.combine_pre, ← combineProjections E a]; exact congrArg (Core.combine (A := A) (B := value E.val 1) (T := S.toSSet) (k := l)) (funext t)
  obtain ⟨d,K,da,ks,k₀,k₁⟩ := liftToImage (postCat (E.property l) A) S a
    (Core.combine b) (Core.combine H) hs ht
  refine ⟨d,fun o => K ≫ postCore A (entry _ l o),da,fun o => ?_⟩
  simp only [← Category.assoc]
  exact ⟨componentOfBundle ks o,componentOfBundle k₀ o,
    componentOfBundle (k₁.trans (combineProjections E d).symm) o⟩

end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.Graded
open Mot Mot.SmallCategories SSet PanelStages Active Boundary FlagAction

lemma projectionsAt {T A D : SSet.{v}} (E : SymmetricMonoidal.{v}) (l : ℕ)
    (e : D = value E.val l) (S : T.Subcomplex)
    (a : S.toSSet ⟶ space A D)
    (b : Fin l → (T ⟶ space A (value E.val 1)))
    (H : Fin l → (S.toSSet ⊗ Δ[1] ⟶ space A (value E.val 1)))
    (s : ∀ o, ι₀ ≫ H o = S.ι ≫ b o)
    (t : ∀ o, ι₁ ≫ H o = a ≫ postCore A (eqToHom e ≫ projection E.val l o)) :
    ∃ (d : T ⟶ space A D) (K : Fin l → (T ⊗ Δ[1] ⟶ space A (value E.val 1))),
      S.ι ≫ d = a ∧ ∀ o, (S.ι ▷ Δ[1]) ≫ K o = H o ∧ ι₀ ≫ K o = b o ∧
        ι₁ ≫ K o = d ≫ postCore A (eqToHom e ≫ projection E.val l o) := by
  subst D
  simp only [eqToHom_refl,Category.id_comp] at t ⊢
  exact terminalProjections E l S a b H s t

/-- Local calculation for a single last horn. Only a relative path
in the mapping space is required to construct the upper simplex.
The arrow need not be a projection, or have any lifting property. -/
def LastHornPath : Prop :=
  ∀ (n : ℕ) (B : Shell.{v} ⦋n+2⦌)
    (i : Index ⦋n+2⦌) (X Y : Simplex.{v} ⦋n+2⦌)
    (P : Pair i X Y), OnHorn B i X → OnFace B i Y →
    ∀ (H : (Λ[n+3,Fin.last _] : SSet) ⟶ Categories.{v})
      (D : SSet.{v}) [D.Quasicategory] (g : (X.ob (last _)).val ⟶ D),
      Monoidal.Realizes (H.app _ (horn.edge₃ _ (Fin.last _)
        (Fin.last (n+2)).castSucc (Fin.last _) (Fin.le_last _) (by omega))) g →
      (∀ j : Fin (n+3), Categories.δ (Fin.last _) (SSet.yonedaEquiv
        (horn.ι (Fin.last _) j.castSucc (Fin.castSucc_lt_last j).ne ≫ H)) =
        SSet.yonedaEquiv (boundary.ι j ≫ B)) →
      let S := Core.fixedFlags.{v} (0 : Index ⦋n+2⦌) (last _)
      let T := Core.flags.{v} (0 : Index ⦋n+2⦌) (last _)
      let V := space (X.ob 0).val D
      ∃ (b : T ⟶ V) (W : S.toSSet ⊗ Δ[1] ⟶ V),
        ι₀ ≫ W = S.ι ≫ b ∧ ι₁ ≫ W = Boundary.rim P ≫ postCore _ g ∧
        ∀ (d : Long X) (ed : Extends P d) (K : T ⊗ Δ[1] ⟶ V),
          (S.ι ▷ Δ[1]) ≫ K = W → ι₀ ≫ K = b → ι₁ ≫ K = d ≫ postCore _ g →
          ∃ z : Categories.{v} _⦋n+3⦌, Categories.δ (Fin.last _) z = updated P d ed ∧
            ∀ j (hj : j ≠ Fin.last _), Categories.δ j z =
              SSet.yonedaEquiv (horn.ι (Fin.last _) j hj ≫ H)

theorem projectionsOfPath (path : LastHornPath.{v}) : ProjectionHorns.{v} := by
  intro n l E B H endpoint proj agree
  let i : Index ⦋n+2⦌ := Fin.succ 0
  have hi : 0 < i := Fin.succ_pos _
  have hl : i < last ⦋n+2⦌ := by change 1 < n+2; omega
  obtain ⟨X,hx⟩ := hornReference (n := ⦋n+2⦌) B hi hl
  obtain ⟨Y,hy⟩ := faceReference (n := ⦋n+2⦌) B hi hl
  let P := pair_of B hi hl hx hy
  have e : (X.ob (last _)).val = value E.val l := by
    let f := SimplexCategory.const ⦋1⦌ ⦋n+2⦌ (last _)
    have avoid : Avoids 0 f := by
      intro t
      exact (hi.trans hl).ne'
    have miss : Miss f := by
      intro su
      obtain ⟨t,u⟩ := su 0
      exact avoid t u
    have u := hx _ f miss ⟨0,hi.ne,avoid⟩
    exact (congrArg (fun Z => (Z.ob 0).val) u).trans endpoint
  have := Transitions.valueQuasi E 1
  have g (o : Fin l) : Monoidal.Realizes ((H o).app _ (horn.edge₃ _ (Fin.last _)
      (Fin.last (n+2)).castSucc (Fin.last _) (Fin.le_last _) (by omega)))
      (eqToHom e ≫ projection E.val l o) := by
    obtain ⟨s,t,u⟩ := proj o
    refine ⟨s.trans e.symm,t,?_⟩
    rw [← u,eqToHom_trans_assoc]
  choose b W s t lift using fun o =>
    path n B i X Y P hx hy (H o) _ _ (g o) (agree o)
  obtain ⟨d,K,ed,eq⟩ := projectionsAt E l e _ (Boundary.rim P) b W s t
  obtain ⟨z,ez,hz⟩ := Boundary.realize P hx hy ed
  refine ⟨updated P d ed,?_,fun o =>
    lift o d ed (K o) (eq o).1 (eq o).2.1 (eq o).2.2⟩
  intro j
  rw [← hz,← ez,boundary.ι_ι_assoc,stdSimplex.yonedaEquiv_δ_comp]

end GeoVolumeTwo.MotDay.Restriction.Graded
namespace GeoVolumeTwo.MotDay.Restriction.Terminal
open Mot Mot.SmallCategories SSet Opposite FlagAction Boundary
open MotCategoriesQuasi (evaluateFlag diagram_ext fixedAction)
open MotMappingCore.LongHom (Visible singletonFlag)
open Active (stamp pairFlag pairOK ev ev_pre ev_run ev_ext space)
open PanelStages (postCore)

variable {n : ℕ} {m l : SimplexCategory}

def inc (n : ℕ) : ⦋n⦌ ⟶ ⦋n+1⦌ :=
  SimplexCategory.mkHom ⟨Fin.castSucc,fun _ _ h => Fin.castSucc_le_castSucc_iff.mpr h⟩

lemma inc_eq (n : ℕ) : inc n = SimplexCategory.δ (Fin.last _) := by
  ext j : 3
  exact (congrFun Fin.succAbove_last j).symm

abbrev pen (n : ℕ) := (Fin.last n).castSucc
abbrev top (n : ℕ) := Fin.last (n+1)
abbrev Cube (n : ℕ) := Core.flags.{v} (0 : Index ⦋n⦌) (Fin.last n)
abbrev Wall (n : ℕ) := Core.fixedFlags.{v} (0 : Index ⦋n⦌) (Fin.last n)

def join (s : Flag ⦋n⦌ m) (u : Index m →o Fin 2) : Flag ⦋n+1⦌ m :=
  fun t => {top n} ∪ Fin.castSucc '' {j | j ∈ s t ∧ (j ≠ Fin.last n ∨ u t = 1)}

lemma joinOK {s : Flag ⦋n⦌ m} (hn : 0 < n) (h : Admissible 0 (Fin.last n) s)
    (u : Index m →o Fin 2) : Admissible 0 (top n) (join s u) := by
  constructor
  · rintro t r e a (z|⟨j,⟨w,b⟩,rfl⟩)
    · exact Or.inl z
    refine Or.inr ⟨j,⟨h.1 e w,b.imp_right fun k => ?_⟩,rfl⟩
    exact le_antisymm (Fin.le_last _) (k.symm.trans_le (u.monotone e))
  · intro t
    exact ⟨Or.inr ⟨0,⟨(h.2 t).1,Or.inl (show (0 : Fin (n+1)) < Fin.last n from hn).ne⟩,rfl⟩,
      Or.inl rfl,fun _ _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩

def cylinder (hn : 0 < n) : Cube.{v} n ⊗ Δ[1] ⟶ Cube (n+1) where
  app _ := ↾fun z => ⟨⟨_,joinOK hn z.1.down.property (stdSimplex.asOrderHom z.2)⟩⟩
  naturality _ _ _ := rfl

lemma join_mem (s : Flag ⦋n⦌ m) (u : Index m →o Fin 2) (j : Fin (n+1)) (t : Index m) :
    j.castSucc ∈ join s u t ↔ j ∈ s t ∧ (j ≠ Fin.last n ∨ u t = 1) := by
  constructor
  · rintro (e|⟨k,h,e⟩)
    · exact ((Fin.castSucc_lt_last j).ne e).elim
    · exact (Fin.castSucc_injective _ e) ▸ h
  · exact fun h => Or.inr ⟨j,h,rfl⟩

def prefixFlag (s : Flag ⦋n+1⦌ m) : Flag ⦋n⦌ m :=
  fun t => {j | j.castSucc ∈ s t ∨ j = Fin.last n}

lemma prefixOK {s : Flag ⦋n+1⦌ m} {b : Fin (n+2)} (h : Admissible 0 b s) :
    Admissible 0 (Fin.last n) (prefixFlag s) :=
  ⟨fun _ _ e _ w => Or.imp_left (fun u => h.1 e u) w,
    fun t => ⟨Or.inl (h.2 t).1,Or.inr rfl,fun _ _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩

def lowerCube (n : ℕ) : Core.flags.{v} (0 : Index ⦋n+1⦌) (pen n) ⟶ Cube n where
  app _ := ↾fun z => ⟨⟨_,prefixOK z.down.property⟩⟩
  naturality _ _ _ := rfl

def coords (n : ℕ) : Cube.{v} (n+1) ⟶ Cube n ⊗ Δ[1] where
  app _ := ↾fun z => (⟨⟨_,prefixOK z.down.property⟩⟩,
    stdSimplex.objEquiv.symm (SimplexCategory.mkHom (stamp (pen n) _ z.down.property.1)))
  naturality _ _ _ := rfl

open Classical in
lemma join_prefix {s : Flag ⦋n+1⦌ m} (h : Admissible 0 (top n) s) :
    join (prefixFlag s) (stamp (pen n) s h.1) = s := by
  funext t
  ext j
  by_cases e : j = top n
  · subst j
    exact iff_of_true (Or.inl rfl) (h.2 t).2.1
  obtain ⟨j,rfl⟩ := Fin.eq_castSucc_of_ne_last e
  rw [join_mem]
  by_cases a : j = Fin.last n
  · subst j
    simp [prefixFlag,pen]
    change (if pen n ∈ s t then (1 : Fin 2) else 0) = 1 ↔ pen n ∈ s t
    simp
  · exact ⟨fun w => Or.resolve_right w.1 a,fun w => ⟨Or.inl w,Or.inl a⟩⟩

lemma join_one {s : Flag ⦋n⦌ m} (h : Admissible 0 (Fin.last n) s) (t : Index m) :
    join s (OrderHom.const _ 1) t = imageFlag (inc n) s t ∪ pairFlag (pen n) (top n) m t := by
  ext j
  constructor
  · rintro (e|⟨k,w,rfl⟩)
    · exact Or.inr (Or.inr e)
    · exact Or.inl ⟨k,w.1,rfl⟩
  · rintro (⟨k,w,rfl⟩|e|e)
    · exact Or.inr ⟨k,⟨w,Or.inr rfl⟩,rfl⟩
    · exact Or.inr ⟨_,⟨(h.2 t).2.1,Or.inr rfl⟩,e.symm⟩
    · exact Or.inl e

lemma prefix_image {s : Flag ⦋n⦌ m} (h : Admissible 0 (Fin.last n) s) :
    prefixFlag (imageFlag (inc n) s) = s := by
  funext t
  ext j
  constructor
  · rintro (⟨k,w,e⟩|rfl)
    · exact (Fin.castSucc_injective (n+1) e) ▸ w
    · exact (h.2 t).2.1
  · exact fun w => Or.inl ⟨_,w,rfl⟩

lemma image_prefix {s : Flag ⦋n+1⦌ m} (h : Admissible 0 (pen n) s) :
    imageFlag (inc n) (prefixFlag s) = s := by
  funext t
  ext j
  constructor
  · rintro ⟨k,w,rfl⟩
    rcases w with w|rfl
    · exact w
    · exact (h.2 t).2.1
  · intro w
    have ne := (lt_of_le_of_lt ((h.2 t).2.2 w).2 (Fin.castSucc_lt_last _)).ne
    obtain ⟨k,rfl⟩ := Fin.eq_castSucc_of_ne_last ne
    exact ⟨k,Or.inl w,rfl⟩

lemma miss_cast {j : Fin (n+1)} {s : Flag ⦋n+1⦌ m} (hj : j ≠ Fin.last n)
    (w : Skips j.castSucc s) : Skips j (prefixFlag s) :=
  fun t k => w t (Or.resolve_right k hj)

lemma forced_cast {j : Fin (n+1)} {s : Flag ⦋n+1⦌ m} (w : ∀ t, j.castSucc ∈ s t) :
    ∀ t, j ∈ prefixFlag s t := fun t => Or.inl (w t)

open Classical in
lemma stamp_no {s : Flag ⦋n+1⦌ m} (h : Monotone s) (w : Skips (pen n) s) :
    stamp (pen n) s h = OrderHom.const _ 0 := by
  apply OrderHom.ext; funext t
  exact ite_eq_right (w t)

open Classical in
lemma stamp_yes {s : Flag ⦋n+1⦌ m} (h : Monotone s) (w : ∀ t, pen n ∈ s t) :
    stamp (pen n) s h = OrderHom.const _ 1 := by
  apply OrderHom.ext; funext t
  exact ite_eq_left (w t)

abbrev incl (i : Fin (n+1)) := SimplexCategory.δ i.castSucc
abbrev Horn (n : ℕ) := (Λ[n+1,Fin.last _] : SSet) ⟶ Categories.{v}
def front (H : Horn.{v} n) (j : Fin (n+1)) : Simplex.{v} ⦋n⦌ :=
  SSet.yonedaEquiv (horn.ι (Fin.last _) j.castSucc (Fin.castSucc_lt_last j).ne ≫ H)

lemma avoid_delta (j : Fin (n+2)) : Avoids j (SimplexCategory.δ j) :=
  fun _ => Fin.succAbove_ne _ _

lemma front_read (H : Horn.{v} n) {j : Fin (n+1)} (f : m ⟶ ⦋n+1⦌)
    (h : Avoids j.castSucc f) (z : Λ[n+1,Fin.last _].obj (op m))
    (hz : z.val = stdSimplex.objEquiv.symm f)
    {U : Simplex.{v} ⦋n+1⦌} (e : U.restrict (incl j) = front H j) :
    U.restrict f = H.app _ z := by
  obtain ⟨a,rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' f _ h
  have q : z = (horn.ι (Fin.last _) j.castSucc (Fin.castSucc_lt_last j).ne).app _
      (stdSimplex.objEquiv.symm a) := by
    apply Subtype.ext
    rw [hz]
    rfl
  rw [q]
  change Categories.map (a ≫ incl j).op U = _
  rw [op_comp,Categories.map_comp]
  change Categories.map a.op (U.restrict (incl j)) = _
  rw [e]
  let M := horn.ι (Fin.last _) j.castSucc (Fin.castSucc_lt_last j).ne ≫ H
  change Categories.map a.op (SSet.yonedaEquiv M) = M.app _ (stdSimplex.objEquiv.symm a)
  conv => rhs; rw [← SSet.yonedaEquiv.symm_apply_apply M]
  exact (yonedaEquiv_symm_app_objEquiv_symm _ _).symm

lemma lower_read {i : Fin (n+2)} {B : Shell.{v} ⦋n+1⦌} {X : Simplex.{v} ⦋n+1⦌}
    (hx : OnHorn B i X) (j : Fin (n+2)) (ne : j ≠ i) :
    Categories.δ j X = SSet.yonedaEquiv (boundary.ι j ≫ B) := by
  have h := avoid_delta j
  have k : Miss (SimplexCategory.δ j) := fun u => by
    obtain ⟨b,e⟩ := u j
    exact h b e
  refine (hx _ _ k ⟨j,ne,h⟩).trans ?_
  rw [SSet.yonedaEquiv_comp]
  apply congrArg (B.app _)
  apply Subtype.ext
  change _ = SSet.yonedaEquiv (boundary.ι j ≫ ∂Δ[n+1].ι)
  rw [boundary.ι_ι]
  rfl

lemma reference {i : Fin (n+2)} {B : Shell.{v} ⦋n+1⦌} {X : Simplex.{v} ⦋n+1⦌}
    (hi : 0 < i) (hx : OnHorn B i X) (H : Horn.{v} (n+1))
    (eq : ∀ j, Categories.δ (Fin.last _) (front H j) = SSet.yonedaEquiv (boundary.ι j ≫ B)) :
    ∃ U : Simplex.{v} ⦋n+2⦌, U.restrict (inc _) = X ∧
      ∀ j, j ≠ i → U.restrict (incl j) = front H j := by
  let f : ∀ j : Fin (n+3), j ≠ i.castSucc → (Δ[n+1] ⟶ Categories.{v}) :=
    fun j _ => if g : j = Fin.last _ then SSet.yonedaEquiv.symm X else
      horn.ι (Fin.last _) j g ≫ H
  have ok : horn.IsCompatible f := by
    intro j k hj hk lt
    dsimp only [f]
    rw [dite_eq_right (Fin.ne_last_of_lt lt)]
    split
    · next e =>
      subst k
      obtain ⟨j,rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt lt)
      rw [Fin.castPred_castSucc]
      apply SSet.yonedaEquiv.injective
      erw [stdSimplex.yonedaEquiv_δ_comp,stdSimplex.yonedaEquiv_δ_comp,Equiv.apply_symm_apply]
      exact (eq j).trans (lower_read hx j (fun e => hj (congrArg Fin.castSucc e))).symm
    · next g => exact (horn.IsCompatible.of_hom H).δ_pred_comp _ _ _ g lt
  have : Categories.{v}.Quasicategory := MotCategoriesQuasi.quasi
  obtain ⟨y,hy⟩ := Quasicategory.hornFilling
    (show 0 < i.castSucc from hi) (Fin.castSucc_lt_last i) ok.desc
  have v (j : Fin (n+3)) (h : j ≠ i.castSucc) :
      Categories.δ j (SSet.yonedaEquiv y) = SSet.yonedaEquiv (f j h) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp,← ok.ι_desc j h,hy,horn.ι_ι_assoc]
  refine ⟨SSet.yonedaEquiv y,?_,?_⟩
  · rw [inc_eq]
    exact (v _ (Fin.castSucc_lt_last i).ne').trans (by simp [f]; exact SSet.yonedaEquiv.apply_symm_apply _)
  · intro j ne
    exact (v _ (show j.castSucc ≠ i.castSucc from fun e => ne (Fin.castSucc_injective _ e))).trans
      (by simp only [f,dite_eq_right (Fin.castSucc_lt_last j).ne]; rfl)

lemma missingReference (H : Horn.{v} n) (i : Fin (n+1)) :
    ∃ V : Simplex.{v} ⦋n+1⦌, V.restrict (incl i) = front H i := by
  refine ⟨Categories.σ i (front H i),?_⟩
  change Categories.map (incl i).op (Categories.map (SimplexCategory.σ i).op (front H i)) = _
  have w : incl i ≫ SimplexCategory.σ i = 𝟙 _ := SimplexCategory.δ_comp_σ_self
  have g := congrArg (fun f : ⦋n⦌ ⟶ ⦋n⦌ => Categories.map f.op (front H i)) w
  rw [op_comp,Categories.map_comp,op_id,Categories.map_id] at g
  exact g

variable {i : Fin (n+1)} {U V : Simplex.{v} ⦋n+1⦌}

structure Charts (i : Fin (n+1)) (U V : Simplex.{v} ⦋n+1⦌) : Prop where
  left : 0 < i
  right : i < Fin.last n
  same : ∀ {l : SimplexCategory} (f : l ⟶ ⦋n+1⦌), Avoids i.castSucc f →
    ∀ j : Fin (n+1), j ≠ i → Avoids j.castSucc f → U.restrict f = V.restrict f

lemma chartsOf (li : 0 < i) (ri : i < Fin.last n) {H : Horn.{v} n}
    (hu : ∀ j, j ≠ i → U.restrict (incl j) = front H j)
    (hv : V.restrict (incl i) = front H i) : Charts i U V := by
  refine ⟨li,ri,?_⟩
  intro l f fi j ne fj
  have mem : stdSimplex.objEquiv.{v+1}.symm f ∈ Λ[n+1,Fin.last _].obj (op l) := by
    exact (mem_horn_iff_notMem_range _ _).mpr
      ⟨_,(Fin.castSucc_lt_last i).ne,by rintro ⟨a,e⟩; exact fi a e⟩
  exact (front_read H f fj ⟨_,mem⟩ rfl (hu _ ne)).trans
    (front_read H f fi ⟨_,mem⟩ rfl hv).symm

variable (C : Charts i U V)
include C

lemma Charts.ob {a : Fin (n+2)} (ha : a ≠ i.castSucc) : U.ob a = V.ob a := by
  let f := ⦋0⦌.const ⦋n+1⦌ a
  have e : U.restrict f = V.restrict f := by
    by_cases h : a = 0
    · exact C.same f (fun _ => ha) _ C.right.ne' (fun _ => h.trans_ne
        (show (0 : Fin (n+2)) < pen n from C.left.trans C.right).ne)
    exact C.same f (fun _ => ha) _ C.left.ne (fun _ => h)
  exact congrArg (fun Z => Z.ob 0) e

lemma Charts.flag {a b : Fin (n+2)} {s : Flag ⦋n+1⦌ m} (h : Admissible a b s)
    (sk : Skips i.castSucc s) {j : Fin (n+1)} (ne : j ≠ i) (sj : Skips j.castSucc s) :
    HEq (evaluateFlag U h) (evaluateFlag V h) := by
  obtain ⟨p,e,r⟩ := MotMappingCore.LongHom.retractFlag h
  have avoid (k : Fin (n+2)) (w : Skips k s) : Avoids k p := by
    intro x eq
    obtain ⟨t,u⟩ := r x
    exact w t (eq ▸ u)
  refine (fixedAction U h e).symm.trans ?_
  rw [C.same p (avoid _ sk) _ ne (avoid _ sj)]
  exact fixedAction V h e

open MotMappingCore.LongHom (Known part_ok part)

lemma Charts.cut {s : Flag ⦋n+1⦌ m} (h : Admissible 0 (top n) s)
    (sk : Skips i.castSucc s) {j : Fin (n+1)}
    (hj : 0 < j) (hj' : j < Fin.last n) (w : ∀ t, j.castSucc ∈ s t) :
    HEq (evaluateFlag U h) (evaluateFlag V h) := by
  have ne : j.castSucc ≠ i.castSucc := fun e => sk 0 (e ▸ w 0)
  have lft := C.flag (part_ok h.1 (fun t => (h.2 t).1) w (Fin.zero_le _))
    (fun t z => sk t z.1) C.right.ne'
    (fun _ z => (Fin.castSucc_lt_castSucc_iff.mpr hj').not_ge z.2.2)
  have rgt := C.flag (part_ok h.1 w (fun t => (h.2 t).2.1) (Fin.le_last _))
    (fun t z => sk t z.1) C.left.ne
    (fun _ z => (show (0 : Fin (n+2)) < j.castSucc from hj).not_ge z.2.1)
  have comp {A B D A' B' D' : Type v} {f : A → B} {g : B → D}
      {f' : A' → B'} {g' : B' → D'} (ha : A = A') (hb : B = B') (hc : D = D')
      (hf : HEq f f') (hg : HEq g g') : HEq (g ∘ f) (g' ∘ f') := by
    subst_vars
    rfl
  have act (Z : Simplex.{v} ⦋n+1⦌) :
      evaluateFlag Z h =
        evaluateFlag Z (part_ok h.1 w (fun t => (h.2 t).2.1) (Fin.le_last _)) ∘
        evaluateFlag Z (part_ok h.1 (fun t => (h.2 t).1) w (Fin.zero_le _)) :=
    funext (split_run Z (Fin.zero_le _) (Fin.le_last _) s h w)
  rw [act U,act V]
  let obj := fun Z : InfinityCategory.{v} => Z.val.obj (op m)
  exact comp (congrArg obj (C.ob ((show 0 < i.castSucc from C.left).ne)))
    (congrArg obj (C.ob ne)) (congrArg obj (C.ob (Fin.castSucc_lt_last i).ne')) lft rgt

lemma Charts.pos : 0 < n := C.left.trans C.right

def Charts.alt (C : Charts i U V) : Long U :=
  changeEnds (C.ob ((show 0 < i.castSucc from C.left).ne)) (C.ob (Fin.castSucc_lt_last i).ne')
    (actions V 0 (top n))

lemma Charts.alt_run {s : Flag ⦋n+1⦌ m} (h : Admissible 0 (top n) s) :
    HEq (run (Core.action C.alt h)) (evaluateFlag V h) := by
  unfold evaluateFlag
  rw [← recover V s h]
  exact changeEnds_run _ _ _ _

lemma Charts.matchAt {s : Flag ⦋n+1⦌ m} (h : Admissible 0 (top n) s)
    (sk : Skips i.castSucc s) (k : Known 0 (Fin.last n) i (prefixFlag s) ∨ Skips (pen n) s) :
    (actions U 0 (top n)).app (op m) ⟨⟨s,h⟩⟩ = C.alt.app (op m) ⟨⟨s,h⟩⟩ := by
  apply point_ext
  intro l α g
  rw [recover]
  apply eq_of_heq
  refine HEq.trans ?_ (C.alt_run g).symm
  have sk' : Skips i.castSucc (s ∘ α.toOrderHom) := fun _ => sk _
  rcases k with ⟨j,hj,hj',w|⟨e,w⟩⟩|w
  · exact C.cut g sk' hj hj' (fun t => Or.resolve_right (w _) hj'.ne)
  · exact C.flag g sk' e (fun t u => w _ (Or.inl u))
  · exact C.flag g sk' C.right.ne' (fun _ => w _)

omit C in
lemma prefix_join {s : Flag ⦋n⦌ m} (h : Admissible 0 (Fin.last n) s) (u : Index m →o Fin 2) :
    prefixFlag (join s u) = s := by
  funext t
  ext j
  change (_ ∨ _) ↔ _
  rw [join_mem]
  by_cases e : j = Fin.last n
  · subst j; exact iff_of_true (Or.inr rfl) (h.2 t).2.1
  exact ⟨fun w => (w.resolve_right e).1,fun w => Or.inl ⟨w,Or.inl e⟩⟩

lemma Charts.overlap (z : (Cube.{v} n ⊗ Δ[1] : SSet).obj (op m))
    (sk : Skips i z.1.down.val) (k : Known 0 (Fin.last n) i z.1.down.val) :
    (cylinder C.pos ≫ actions U 0 (top n)).app _ z =
    (cylinder C.pos ≫ C.alt).app _ z := by
  apply C.matchAt
  · intro t e
    exact sk t ((join_mem _ _ i t).mp e).1
  · exact Or.inl (by rw [prefix_join z.1.down.property];exact k)

abbrev Charts.base (C : Charts i U V) := cylinder C.pos ≫ actions U 0 (top n)
abbrev Charts.extra (C : Charts i U V) := cylinder C.pos ≫ C.alt

open Classical in
def Charts.wall (C : Charts i U V) :
    (Wall n).toSSet ⊗ Δ[1] ⟶ SpaceOf (U.ob 0) (U.ob (top n)) where
  app m := ↾fun z => if Skips i z.1.val.down.val then C.extra.app m (z.1.val,z.2)
    else C.base.app m (z.1.val,z.2)
  naturality := by
    intro m l α
    apply ConcreteCategory.hom_ext
    intro z
    let T := Cube.{v} n ⊗ Δ[1]
    let a : T.obj m := (z.1.val,z.2)
    let s := a.1.down.val
    change (if Skips i (s ∘ α.unop.toOrderHom) then C.extra.app l (T.map α a)
      else C.base.app l (T.map α a)) =
      (SpaceOf _ _).map α (if Skips i s then C.extra.app m a else C.base.app m a)
    split_ifs with e u u
    · exact NatTrans.naturality_apply _ _ _
    · rw [← NatTrans.naturality_apply]
      have k := (dichotomy (i := i) (show 0 < Fin.last n from C.pos) z.1.property).resolve_left u
      apply Eq.symm
      apply C.overlap (m := l.unop) (T.map α a) e
      rcases k with ⟨j,p,q,w|⟨b,w⟩⟩
      · exact ⟨j,p,q,Or.inl fun _ => w _⟩
      · exact ⟨j,p,q,Or.inr ⟨b,fun _ => w _⟩⟩
    · exact (e (fun _ => u _)).elim
    · exact NatTrans.naturality_apply _ _ _

lemma Charts.zero :
    ι₀ ≫ C.wall = (Wall n).ι ≫ ι₀ ≫ C.base := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro z
  classical
  let a := ι₀.app m z.val
  change (if Skips i z.val.down.val then C.extra.app _ a else C.base.app _ a) = C.base.app _ a
  split
  · next sk =>
    apply Eq.symm
    apply C.matchAt
    · intro t e
      exact sk t ((join_mem _ _ i t).mp e).1
    · right
      intro t e
      have v := ((join_mem _ _ (Fin.last n) t).mp e).2.resolve_left (not_not.mpr rfl)
      exact (by decide : (0 : Fin 2) ≠ 1) v
  · rfl

omit C in
lemma lowerAgree {n : ℕ} {B : Shell.{v} ⦋n+1⦌}
    {i : Fin (n+2)} {Y : Simplex.{v} ⦋n+1⦌} (hy : OnFace B i Y)
    {V : Simplex.{v} ⦋n+2⦌}
    (e : Categories.δ (Fin.last _) (V.restrict (incl i)) =
      SSet.yonedaEquiv (boundary.ι i ≫ B)) :
    ∀ {l : SimplexCategory} (f : l ⟶ ⦋n+1⦌), Avoids i f →
      (V.restrict (inc _)).restrict f = Y.restrict f := by
  have h := avoid_delta i
  have k : Miss (SimplexCategory.δ i) := by
    rintro u
    obtain ⟨b,w⟩ := u i
    exact h b w
  have a : Y.restrict (SimplexCategory.δ i) = SSet.yonedaEquiv (boundary.ι i ≫ B) := by
    refine (hy _ _ k h).trans ?_
    rw [SSet.yonedaEquiv_comp]
    apply congrArg (B.app _)
    apply Subtype.ext
    change _ = SSet.yonedaEquiv (boundary.ι i ≫ ∂Δ[n+1].ι)
    rw [boundary.ι_ι]
    rfl
  intro l f w
  obtain ⟨b,rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' f _ w
  rw [CoherentSimplex.restrict_comp,CoherentSimplex.restrict_comp b _ Y,a,← e,inc_eq,
    ← CoherentSimplex.restrict_comp (SimplexCategory.δ i) _ V,
    show SimplexCategory.δ i ≫ SimplexCategory.δ (Fin.last (n+2)) = _ from SimplexCategory.δ_comp_δ (Fin.le_last i),
    CoherentSimplex.restrict_comp (SimplexCategory.δ (Fin.last _))]
  rfl

omit C in
lemma post_run {T A B D : SSet.{v}} (f : T ⟶ space A B) (g : B ⟶ D)
    (z : T.obj (op m)) (x : A.obj (op m)) :
    run (Core.family ((f ≫ postCore A g).app _ z).val) x =
      g.app _ (run (Core.family (f.app _ z).val) x) := by
  change run (Core.family (((ihom A).map g).app _ (f.app _ z).val)) x = _
  rw [Core.family,← SSet.yonedaEquiv_symm_comp,uncurry_natural_right,Core.family]
  rfl

abbrev edgeMap (n : ℕ) :=
  stdSimplex.objEquiv (stdSimplex.edge.{v+1} (n+1) (pen n) (top n) (Fin.le_last _))

abbrev finalMap (U : Simplex.{v} ⦋n+1⦌) :
    (U.ob (pen n)).val ⟶ (U.ob (top n)).val :=
  edgeFunctor (U.restrict (edgeMap.{v} n))

omit C in
lemma edge_eval (U : Simplex.{v} ⦋n+1⦌) (x : (U.ob (pen n)).val.obj (op m)) :
    (finalMap U).app _ x = evaluateFlag U (pairOK (Fin.le_last (pen n)) m) x := by
  exact ConcreteCategory.congr_hom (Active.chartEdge U (Fin.le_last (pen n)) m) x

variable {Y : Simplex.{v} ⦋n⦌} (P : Pair i (U.restrict (inc n)) Y)
  (agree : ∀ {l : SimplexCategory} (f : l ⟶ ⦋n⦌), Avoids i f →
      (V.restrict (inc _)).restrict f = Y.restrict f)

include agree in
omit C in
lemma Charts.lower {s : Flag ⦋n⦌ m} (h : Admissible 0 (Fin.last n) s)
    (sk : Skips i s) :
    HEq (evaluateFlag Y h) (evaluateFlag V (admissible_image (inc n) h)) := by
  obtain ⟨p,e,r⟩ := MotMappingCore.LongHom.retractFlag h
  have w : Avoids i p := by
    intro x eq
    obtain ⟨t,u⟩ := r x
    exact sk t (eq ▸ u)
  refine (fixedAction Y h e).symm.trans ?_
  rw [← agree p w]
  exact fixedAction (V.restrict (inc n)) h e

lemma Charts.edgeSame :
    HEq (evaluateFlag U (pairOK (Fin.le_last (pen n)) m))
      (evaluateFlag V (pairOK (Fin.le_last (pen n)) m)) := by
  refine C.flag _ ?_ C.left.ne ?_
  · intro t e
    rcases e with e|e
    · exact (Fin.castSucc_lt_castSucc_iff.mpr C.right).ne e
    · exact (Fin.castSucc_lt_last i).ne e
  · intro t e
    rcases e with e|e
    · exact (show (0 : Fin (n+2)) < pen n from C.pos).ne e
    · exact (Fin.castSucc_lt_last (0 : Fin (n+1))).ne e

include agree in
lemma Charts.endAlt {s : Flag ⦋n⦌ m} (h : Admissible 0 (Fin.last n) s)
    (sk : Skips i s) (x : (U.ob 0).val.obj (op m)) :
    run (Core.action C.alt (joinOK C.pos h (OrderHom.const _ 1))) x =
      evaluateFlag U (pairOK (Fin.le_last (pen n)) m) (run (Core.action (other P) h) x) := by
  let k := joinOK C.pos h (OrderHom.const _ 1)
  let g := pairOK (Fin.le_last (pen n)) m
  exact MotCategoriesQuasi.moveComp (m := m)
    (C.ob (show (0 : Fin (n+2)) < i.castSucc from C.left).ne)
    (C.ob (Fin.castSucc_lt_castSucc_iff.mpr C.right).ne')
    (C.ob (Fin.castSucc_lt_last i).ne')
    ((other_run P h).trans (Charts.lower agree h sk)) C.edgeSame (C.alt_run k)
    (V.comp _ _ _ _ _ _ _ (admissible_image (inc n) h) g k (join_one h)) x

include agree in
lemma Charts.endWall (z : (Wall.{v} n).toSSet.obj (op m)) (x : (U.ob 0).val.obj (op m)) :
    run (Core.family ((ι₁ ≫ C.wall).app _ z).val) x =
      evaluateFlag U (pairOK (Fin.le_last (pen n)) m)
        (run (Core.family ((rim P).app _ z).val) x) := by
  classical
  let s := z.val.down.val
  have h : Admissible 0 (Fin.last n) s := z.val.down.property
  let k := joinOK C.pos h (OrderHom.const _ 1)
  let g := pairOK (Fin.le_last (pen n)) m
  change run (Core.family (if Skips i s then C.extra.app _ (ι₁.app _ z.val)
    else C.base.app _ (ι₁.app _ z.val)).val) x =
    evaluateFlag U g (run (Core.family (if Skips i s then (other P).app _ z.val
      else (actions (U.restrict (inc n)) 0 (Fin.last n)).app _ z.val).val) x)
  by_cases sk : Skips i s
  · rw [ite_eq_left sk,ite_eq_left sk]
    exact C.endAlt P agree h sk x
  · rw [ite_eq_right sk,ite_eq_right sk]
    change run (Core.action (actions U 0 (top n)) k) x =
      evaluateFlag U g (run (Core.action (actions (U.restrict (inc n)) 0 (Fin.last n)) h) x)
    rw [recover,recover]
    exact U.comp _ _ _ _ _ _ _ (admissible_image (inc n) h) g k (join_one h) x

include agree in
lemma Charts.one :
    ι₁ ≫ C.wall = rim P ≫ postCore _ (finalMap U) := by
  apply ev_ext
  intro m z x
  exact (ev_run (ι₁ ≫ C.wall) z x).symm.trans ((C.endWall P agree z x).trans
    ((edge_eval U _).symm.trans ((post_run (rim P) (finalMap U) z x).symm.trans
      (ev_run (rim P ≫ postCore _ (finalMap U)) z x))))

end GeoVolumeTwo.MotDay.Restriction.Terminal
namespace GeoVolumeTwo.MotDay.Restriction.Terminal
open Mot Mot.SmallCategories SSet Opposite FlagAction Boundary
open MotCategoriesQuasi (evaluateFlag diagram_ext fixedAction)
open MotMappingCore.LongHom (Visible singletonFlag Known part_ok part)
open Active (stamp pairFlag pairOK ev ev_pre ev_run ev_ext space)
open PanelStages (postCore)
variable {n : ℕ} {m l : SimplexCategory}
variable {i : Fin (n+1)} {U V : Simplex.{v} ⦋n+1⦌}
variable (C : Charts i U V)
variable {Y : Simplex.{v} ⦋n⦌} (P : Pair i (U.restrict (inc n)) Y)
  (agree : ∀ {l : SimplexCategory} (f : l ⟶ ⦋n⦌), Avoids i f →
      (V.restrict (inc _)).restrict f = Y.restrict f)


/-- A common lower extension together with a cylinder for this output. -/
structure Fill (C : Charts i U V) (P : Pair i (U.restrict (inc n)) Y) where
  d : Long (U.restrict (inc n))
  ed : Extends P d
  K : Cube n ⊗ Δ[1] ⟶ SpaceOf (U.ob 0) (U.ob (top n))
  side : ((Wall n).ι ▷ Δ[1]) ≫ K = C.wall
  start : ι₀ ≫ K = ι₀ ≫ C.base
  stop : ι₁ ≫ K = d ≫ postCore _ (finalMap U)

variable {C P} (L : Fill C P) {a b c : Fin (n+2)} {s t r : Flag ⦋n+1⦌ m}

/-- Only the two actions from zero to the final two vertices change. -/
def Fill.maps (a b : Fin (n+2)) : Core.flags a b ⟶ SpaceOf (U.ob a) (U.ob b) :=
  if h : a = 0 ∧ b = pen n then
    by obtain ⟨rfl,rfl⟩ := h; exact lowerCube n ≫ L.d
  else if h : a = 0 ∧ b = top n then
    by obtain ⟨rfl,rfl⟩ := h; exact coords n ≫ L.K
  else actions U a b

def Fill.act (h : Admissible a b s) := run (Core.action (L.maps a b) h)

lemma Fill.short (h : Admissible a b s) (e : a ≠ 0 ∨ (b ≠ pen n ∧ b ≠ top n)) :
    L.act h = evaluateFlag U h := by
  rw [Fill.act,Fill.maps,dite_eq_right (by tauto),dite_eq_right (by tauto),recover]
  rfl

lemma Fill.low (h : Admissible 0 (pen n) s) :
    L.act h = run (Core.action L.d (prefixOK h)) := by
  rw [Fill.act,Fill.maps,dite_eq_left ⟨rfl,rfl⟩]
  rfl

def coord {s : Flag ⦋n+1⦌ m} (h : Admissible 0 (top n) s) :
    (Cube.{v} n ⊗ Δ[1] : SSet).obj (op m) := (coords n).app _ ⟨⟨s,h⟩⟩

lemma Fill.high (h : Admissible 0 (top n) s) :
    L.act h = run (Core.family (L.K.app _ (coord h)).val) := by
  rw [Fill.act,Fill.maps,dite_eq_right (fun e => (Fin.castSucc_lt_last _).ne e.2.symm),
    dite_eq_left ⟨rfl,rfl⟩]
  rfl

lemma coord_join (hn : 0 < n) (h : Admissible 0 (top n) s) :
    (cylinder.{v} hn).app _ (coord h) = ⟨⟨s,h⟩⟩ :=
  congrArg ULift.up (Subtype.ext (join_prefix h))

open Classical in
lemma Fill.wallEq (h : Admissible 0 (top n) s)
    (w : Core.Fixed 0 (Fin.last n) (prefixFlag s)) :
    L.K.app _ (coord h) = if Skips i (prefixFlag s) then
      C.extra.app _ (coord h) else C.base.app _ (coord h) := by
  classical
  let z : ((Wall n).toSSet ⊗ Δ[1] : SSet.{v}).obj (op m) := (⟨(coord h).1,w⟩,(coord h).2)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app L.side (op m)) z

lemma Fill.highKnown (h : Admissible 0 (top n) s)
    (w : Known 0 (Fin.last n) i (prefixFlag s)) :
    L.act h = evaluateFlag U h := by
  have u : Core.Fixed 0 (Fin.last n) (prefixFlag s) := by
    rcases w with ⟨j,p,q,r|⟨_,r⟩⟩
    · exact .inr (.inr (.inr ⟨j,p,q,.inr r⟩))
    · exact .inr (.inr (.inr ⟨j,p,q,.inl r⟩))
  have e : L.K.app _ (coord h) = C.base.app _ (coord h) := by
    rw [L.wallEq h u]
    split
    · next sk => exact (C.overlap (coord h) sk w).symm
    · rfl
  rw [L.high,e]
  change run (Core.family ((actions U 0 (top n)).app _ ((cylinder C.pos).app _ (coord h))).val) = _
  rw [coord_join]
  exact congrArg run (recover U s h)

lemma Fill.lowKnown (h : Admissible 0 (pen n) s)
    (w : Known 0 (Fin.last n) i (prefixFlag s)) :
    L.act h = evaluateFlag U h := by
  rw [L.low,onKnown P L.ed _ w]
  change evaluateFlag U (admissible_image (inc n) (prefixOK h)) = _
  unfold evaluateFlag
  congr 2
  exact image_prefix h

lemma Fill.highZero (h : Admissible 0 (top n) s) (w : Skips (pen n) s) :
    L.act h = evaluateFlag U h := by
  have z : coord.{v} h = ι₀.app _ (coord.{v} h).1 := by
    apply Prod.ext
    · rfl
    change stdSimplex.objEquiv.symm (SimplexCategory.mkHom (stamp (pen n) s h.1)) = _
    rw [stamp_no h.1 w]
    rfl
  have e : L.K.app _ (coord h) = C.base.app _ (coord h) := by
    rw [z]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app L.start (op m)) _
  rw [L.high,e]
  change run (Core.family ((actions U 0 (top n)).app _ ((cylinder C.pos).app _ (coord h))).val) = _
  rw [coord_join]
  exact congrArg run (recover U s h)

lemma Fill.penComp (h : Admissible 0 (pen n) s) (g : Admissible (pen n) (top n) t)
    (u : Admissible 0 (top n) r) (e : ∀ j, r j = s j ∪ t j) x :
    L.act u x = L.act g (L.act h x) := by
  have et : t = pairFlag (pen n) (top n) m := by
    funext j
    ext k
    constructor
    · intro w
      have le : pen n ≤ k := ((g.2 j).2.2 w).1
      change k = pen n ∨ k = top n
      change n ≤ k.val at le
      have ub : k.val < n+2 := k.isLt
      by_cases u : k.val = n
      · exact .inl (Fin.ext u)
      exact .inr (Fin.ext (show k.val = n+1 by omega))
    · rintro (w|w)
      · exact w.symm ▸ (g.2 j).1
      · exact w.symm ▸ (g.2 j).2.1
  subst t
  have w : ∀ j, pen n ∈ r j := fun j => by rw [e]; exact Or.inl (h.2 j).2.1
  have pr : prefixFlag r = prefixFlag s := by
    funext j
    ext k
    change (_ ∨ _) ↔ (_ ∨ _)
    rw [e]
    constructor
    · rintro ((z|z|z)|z)
      · exact Or.inl z
      · exact Or.inr (Fin.castSucc_injective _ z)
      · exact ((Fin.castSucc_lt_last k).ne z).elim
      · exact Or.inr z
    exact Or.imp_left Or.inl
  let z : (Cube.{v} n).obj (op m) := ⟨⟨_,prefixOK h⟩⟩
  have q : coord u = ι₁.app _ z := by
    apply Prod.ext
    · exact congrArg ULift.up (Subtype.ext pr)
    · change stdSimplex.objEquiv.symm (SimplexCategory.mkHom (stamp (pen n) r u.1)) = _
      rw [stamp_yes u.1 w]
      rfl
  have a : L.K.app _ (coord u) = (L.d ≫ postCore _ (finalMap U)).app _ z := by
    rw [q]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app L.stop (op m)) z
  rw [L.high,L.low,L.short g (.inl (show (0 : Fin (n+2)) < pen n from C.pos).ne'),
    a]
  exact (post_run L.d (finalMap U) z x).trans (edge_eval U _)

lemma Fill.unit (h : Admissible a a s) x : L.act h x = x := by
  have pos : (0 : Fin (n+2)) < pen n := C.pos
  have lt := Fin.castSucc_lt_last (Fin.last n)
  rw [L.short h (by by_cases e : a = 0
                    · exact Or.inr ⟨e.trans_ne pos.ne,e.trans_ne (pos.trans lt).ne⟩
                    · exact Or.inl e)]
  exact U.unit _ _ _ h (singletonFlag h) x

lemma Fill.cut (h : Admissible a c r) (ab : a < b) (bc : b < c)
    (ne : b ≠ pen n) (w : ∀ t, b ∈ r t) : L.act h = evaluateFlag U h := by
  by_cases ha : a = 0
  · subst a
    obtain ⟨j,rfl⟩ := b.eq_castSucc_of_ne_last (Fin.ne_last_of_lt bc)
    have k : Known 0 (Fin.last n) i (prefixFlag r) :=
      ⟨j,ab,lt_of_le_of_ne (Fin.le_last _) (fun e => ne (congrArg Fin.castSucc e)),
        Or.inl (forced_cast w)⟩
    by_cases ep : c = pen n
    · subst c; exact L.lowKnown h k
    by_cases et : c = top n
    · subst c; exact L.highKnown h k
    exact L.short h (.inr ⟨ep,et⟩)
  exact L.short h (.inl ha)

lemma Fill.comp (h : Admissible a b s) (g : Admissible b c t)
    (u : Admissible a c r) (e : ∀ j, r j = s j ∪ t j) x :
    L.act u x = L.act g (L.act h x) := by
  by_cases l : a = b
  · subst b
    have hr : r = t := by
      funext j
      rw [e,singletonFlag h j,Set.union_eq_self_of_subset_left
        (Set.singleton_subset_iff.mpr (g.2 j).1)]
    subst r
    rw [L.unit h]
  by_cases v : b = c
  · subst c
    have hr : r = s := by
      funext j
      rw [e,singletonFlag g j,Set.union_eq_self_of_subset_right
        (Set.singleton_subset_iff.mpr (h.2 j).2.1)]
    subst r
    rw [L.unit g]
  have ab := lt_of_le_of_ne ((h.2 0).2.2 (h.2 0).1).2 l
  have bc := lt_of_le_of_ne ((g.2 0).2.2 (g.2 0).1).2 v
  have nb := ((Fin.zero_le _).trans_lt ab).ne'
  by_cases ha : a = 0
  · by_cases bp : b = pen n
    · have ct : c = top n := by
        rw [bp] at bc
        change n < c.val at bc
        exact Fin.ext (show c.val = n+1 by omega)
      subst a b c
      exact L.penComp h g u e x
    rw [L.cut u ab bc bp (fun j => by rw [e]; exact Or.inl (h.2 j).2.1),
      L.short h (.inr ⟨bp,Fin.ne_last_of_lt bc⟩),L.short g (.inl nb)]
    exact U.comp _ _ _ _ _ _ _ h g u e x
  rw [L.short u (.inl ha),L.short h (.inl ha),L.short g (.inl nb)]
  exact U.comp _ _ _ _ _ _ _ h g u e x

def Fill.build : Simplex.{v} ⦋n+1⦌ where
  ob := U.ob
  act a b _ _ h := Core.action (L.maps a b) h
  inv _ _ _ _ h _ := actionGood h
  natural _ _ _ _ h _ α g := actionNat _ h α g
  unit _ _ _ h _ := L.unit h
  comp _ _ _ _ _ _ _ h g u e := L.comp h g u e

lemma Fill.frontFlag {j : Fin (n+1)} (ne : j ≠ i) (h : Admissible a b s)
    (w : Skips j.castSucc s) : L.act h = evaluateFlag U h := by
  by_cases ha : a = 0
  · subst a
    have lj : 0 < j := lt_of_le_of_ne (Fin.zero_le _) (by
      rintro rfl; exact w 0 (h.2 0).1)
    by_cases ej : j = Fin.last n
    · subst j
      by_cases bt : b = top n
      · subst b; exact L.highZero h w
      exact L.short h (.inr ⟨by rintro rfl; exact w 0 (h.2 0).2.1,bt⟩)
    have k : Known 0 (Fin.last n) i (prefixFlag s) :=
      ⟨j,lj,lt_of_le_of_ne (Fin.le_last _) ej,Or.inr ⟨ne,miss_cast ej w⟩⟩
    by_cases ep : b = pen n
    · subst b; exact L.lowKnown h k
    by_cases et : b = top n
    · subst b; exact L.highKnown h k
    exact L.short h (.inr ⟨ep,et⟩)
  exact L.short h (.inl ha)

include agree in
lemma Fill.extraFlag (h : Admissible a b s) (w : Skips i.castSucc s) :
    HEq (L.act h) (evaluateFlag V h) := by
  by_cases ha : a = 0
  · subst a
    have sk := miss_cast C.right.ne w
    have u : Core.Fixed 0 (Fin.last n) (prefixFlag s) :=
      .inr (.inr (.inr ⟨i,C.left,C.right,Or.inl sk⟩))
    by_cases ep : b = pen n
    · subst b
      rw [L.low,prescribed P L.ed _ u,ite_eq_left sk]
      refine ((other_run P (prefixOK h)).trans (Charts.lower agree (prefixOK h) sk)).trans ?_
      apply heq_of_eq
      unfold evaluateFlag
      congr 2
      exact image_prefix h
    by_cases et : b = top n
    · subst b
      rw [L.high,L.wallEq h u,ite_eq_left sk]
      change HEq (run (Core.family (C.alt.app _ ((cylinder C.pos).app _ (coord h))).val)) _
      rw [coord_join]
      exact C.alt_run h
    rw [L.short h (.inr ⟨ep,et⟩)]
    have lt : b < pen n := by
      have p : b.val ≠ n := fun e => ep (Fin.ext e)
      have q : b.val ≠ n+1 := fun e => et (Fin.ext e)
      change b.val < n
      omega
    exact C.flag h w C.right.ne' (fun j z => lt.not_ge ((h.2 j).2.2 z).2)
  rw [L.short h (.inl ha)]
  exact C.flag h w C.left.ne (fun j z =>
    ha (le_antisymm ((h.2 j).2.2 z).1 (Fin.zero_le _)))

include agree in
lemma Fill.faces {H : Horn.{v} n} (hu : ∀ j, j ≠ i → U.restrict (incl j) = front H j)
    (hv : V.restrict (incl i) = front H i) (j : Fin (n+1)) :
    L.build.restrict (incl j) = front H j := by
  by_cases e : j = i
  · subst j
    rw [← hv]
    apply diagram_ext
    · exact funext fun a => C.ob (avoid_delta _ a)
    intro a b m s h
    exact L.extraFlag agree (admissible_image (incl i) h)
      (by rintro _ ⟨x,_,hx⟩; exact avoid_delta _ x hx)
  rw [← hu j e]
  apply diagram_ext
  · rfl
  intro a b m s h
  exact heq_of_eq (L.frontFlag e (admissible_image (incl j) h)
    (by rintro _ ⟨x,_,hx⟩; exact avoid_delta _ x hx))

lemma Fill.bottom :
    L.build.restrict (inc n) = updated P L.d L.ed := by
  apply diagram_ext
  · rfl
  intro a b m s h
  apply heq_of_eq
  change L.act (admissible_image (inc n) h) =
    run (Core.action (replace (U.restrict (inc n)) L.d a b) h)
  by_cases e : a = 0 ∧ b = Fin.last n
  · obtain ⟨rfl,rfl⟩ := e
    erw [L.low,Boundary.long]
    unfold Core.action
    congr 4
    exact congrArg ULift.up (Subtype.ext (prefix_image h))
  have k : a.castSucc ≠ 0 ∨ (b.castSucc ≠ pen n ∧ b.castSucc ≠ top n) := by
    by_cases u : a = 0
    · exact .inr ⟨fun z => e ⟨u,Fin.castSucc_injective _ z⟩,Fin.castSucc_lt_last b |>.ne⟩
    exact .inl (fun z => u (Fin.castSucc_injective _ z))
  erw [L.short _ k,Boundary.short _ _ (by exact not_and_or.mp e : a ≠ 0 ∨ b ≠ last ⦋n⦌),recover]
  rfl

/-- Reduce the last horn to a relative cylinder with the given last edge. -/
theorem path : Graded.LastHornPath.{v} := by
  intro n B i X Y P hx hy H D inst g hg eq
  obtain ⟨U,rfl,hu⟩ := reference P.left hx H eq
  obtain ⟨V,hv⟩ := missingReference H i
  let C := chartsOf P.left P.right hu hv
  have agree {l : SimplexCategory} (f : l ⟶ ⦋n+2⦌) (w : Avoids i f) := lowerAgree hy (V := V) (by rw [hv]; exact eq i) f w
  have avoid : Avoids (0 : Fin (n+3)).castSucc (edgeMap.{v} (n+2)) := by
    intro x
    change Fin 2 at x
    fin_cases x
    · exact (show (0 : Fin (n+4)) < pen (n+2) from Nat.succ_pos _).ne'
    · exact (Fin.castSucc_lt_last (0 : Fin (n+3))).ne'
  have read := front_read H _ avoid (horn.edge₃ _ (Fin.last _)
      (Fin.last (n+2)).castSucc (Fin.last _) (Fin.le_last _) (by omega))
      rfl (hu 0 P.left.ne)
  rw [← read] at hg
  obtain ⟨s,t,u⟩ := hg
  subst D
  have eg : g = finalMap U := by
    exact u.symm.trans (by change 𝟙 _ ≫ finalMap U ≫ 𝟙 _ = _; simp)
  subst g
  refine ⟨ι₀ ≫ C.base,C.wall,C.zero,C.one P agree,?_⟩
  intro d ed K side start stop
  let L : Fill C P := ⟨d,ed,K,side,start,stop⟩
  refine ⟨L.build,?_,?_⟩
  · exact (congrArg (fun f => L.build.restrict f) (inc_eq (n+2)).symm).trans L.bottom
  · intro j hj
    obtain ⟨j,rfl⟩ := j.eq_castSucc_of_ne_last hj
    exact L.faces agree hu hv j

end GeoVolumeTwo.MotDay.Restriction.Terminal

namespace GeoVolumeTwo.MotDay.Restriction.Graded

theorem projectionHorns : ProjectionHorns.{v} := projectionsOfPath Terminal.path

end GeoVolumeTwo.MotDay.Restriction.Graded
