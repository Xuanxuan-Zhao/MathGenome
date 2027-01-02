import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomNestedCharts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorStages

noncomputable section
namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomFunctorSpec Block Filtration Filtration.Reedy
open JointTopology.Bundles JointTopology.Bundles.Grass JointTopology.Bundles.Frames
open ThomLevels OrderedSmash.Transition
variable {B : BU}

private theorem finiteCompact (D : FiniteChartBase B) : CompactSpace D.base.X := by
  let : CompactSpace (Frame ℂ D.m D.N) := frameCompact
  have h : Continuous (@spanMap ℂ _ D.m ↑D.N) := continuous_coinduced_rng
  exact Charts.span_surjective.compactSpace h

private theorem uniqueLift (D : FiniteChartBase B) {P : Base B}
    (u v : Over P D.base) : u = v := by
  have e : u.g = v.g := by
    apply ContinuousMap.ext
    intro x
    have h : D.j (u.g x) = D.j (v.g x) := (u.over x).trans (v.over x).symm
    have hinc := (D.inc (u.g x)).symm.trans (h.trans (D.inc (v.g x)))
    have hs : (u.g x : Plane ℂ D.m ↑D.N).space = (v.g x : Plane ℂ D.m ↑D.N).space :=
      congrArg (@Plane.space ℂ _ D.m ⊤) ((B.tower.emb D.m).injective hinc)
    have extPlane : Function.Injective (@Plane.space ℂ _ D.m ↑D.N) := by
      rintro ⟨a,ha⟩ ⟨b,hb⟩ (e : a = b)
      cases e
      rfl
    exact extPlane hs
  cases u
  cases v
  cases e
  rfl

/-- A single factorization on the disjoint union provides both lifts. -/
private theorem coverPair (F : BottSystem B) (P Q : Base B)
    [CompactSpace P.X] [CompactSpace Q.X] :
    ∃ D : FiniteChartBase B, Nonempty (Over P D.base) ∧ Nonempty (Over Q D.base) := by
  obtain ⟨j,hj,fac⟩ := F.finite
  let f : C(P.X ⊕ Q.X,B.Space) :=
    ⟨Sum.elim P.f Q.f,continuous_sumElim.mpr ⟨P.f.continuous,Q.f.continuous⟩⟩
  obtain ⟨m,N,g,hg⟩ := fac f
  exact ⟨⟨m,N,planeHaus m N,j m N,hj m N⟩,
    ⟨⟨⟨fun x => g (.inl x),g.continuous.comp continuous_inl⟩,
      fun x => DFunLike.congr_fun hg (.inl x)⟩⟩,
    ⟨⟨⟨fun x => g (.inr x),g.continuous.comp continuous_inr⟩,
      fun x => DFunLike.congr_fun hg (.inr x)⟩⟩⟩

private theorem finiteSequence (F : BottSystem B) (E : Exhaustion B) :
    ∃ D : ℕ → FiniteChartBase B, ∀ n : ℕ,
      Nonempty (Over (compactBase E ⟨n⟩) (D n).base) ∧
      Nonempty (Over (D n).base (D (n+1)).base) := by
  let K := fun n : ℕ => compactBase E ⟨n⟩
  have inst (n : ℕ) : CompactSpace (K n).X :=
    isCompact_iff_compactSpace.mp (E.compact ⟨n⟩)
  obtain ⟨D₀,h₀,_⟩ := coverPair F (K 0) (K 0)
  have step (n : ℕ) (D : FiniteChartBase B) :
      ∃ L : FiniteChartBase B, Nonempty (Over (K (n+1)) L.base) ∧
        Nonempty (Over D.base L.base) := by
    let := finiteCompact D
    exact coverPair F _ _
  choose next hn using step
  let D : ℕ → FiniteChartBase B := Nat.rec D₀ next
  refine ⟨D,fun n => ⟨?_,(hn n (D n)).2⟩⟩
  cases n with
  | zero => exact h₀
  | succ n => exact (hn n (D n)).1

theorem nestedCharts : nestedChartsSpec := by
  intro B F T E R
  obtain ⟨D,hD⟩ := finiteSequence F E
  let G := fun n => (D n).base
  let l := fun n => (hD n).1.some
  let u := fun n => (hD n).2.some
  have inst (n : ℕ) : CompactSpace (G n).X := finiteCompact (D n)
  choose a b h using fun n => compactCofinal F R (G n) (G n)
  let r : ℕ → ℕ := Nat.rec (max (a 0) (b 0))
    (fun n v => max (v+1) (max (a (n+1)) (b (n+1))))
  have hr : StrictMono r := strictMono_nat_of_lt_succ fun n =>
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have bound (n : ℕ) : max (a n) (b n) ≤ r n := by
    cases n
    · exact le_rfl
    · exact le_max_right _ _
  choose z k p _ s _ e using fun n => h n (r n) (r n)
    ((le_max_left _ _).trans (bound n)) ((le_max_right _ _).trans (bound n))
  let d := fun n => (e n).some
  let c : ChartsAt F T E R := {
    rank := fun i => r i.down
    increasing := fun _ _ v => hr v
    pres := fun i => (p i.down).pull (l i.down)
    z := fun i => (z i.down).comp (onPair (l i.down) (l i.down))
    placed := fun i => Placed.pull (l i.down) (l i.down) (k i.down)
    sum := fun i => (s i.down).pull (mapTarget (l i.down) (l i.down) (z i.down))
    path := fun i => restrictSum (d i.down) (l i.down) (l i.down)
  }
  exact ⟨D,l,u,c.rank,z,d,c,c.increasing,rfl,fun n =>
    ⟨uniqueLift (D (n+1)) _ _,p n,k n,s n,rfl,fun _ _ => rfl⟩⟩

end IndexGeometry.TOP05.ThomFunctor.Exterior
