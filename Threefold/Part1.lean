module

public import Threefold.Core
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Homotopy.Product
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Order.T5
public import Mathlib.Topology.Subpath
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Tactic.Abel

-- Problem: Weakly semiample cotangent bundles and infinite fundamental group
-- Credit: @tangodelta217

@[expose] public section

/-!
# An elliptic threefold over a perturbed diagonal surface

We disprove the proposed implication in complex dimension three. The base is a compact
simply connected complete intersection with explicit quartic symmetric differentials.
A map to a Fermat quartic supplies a holomorphic principal bundle with fiber C/Z[i].
Two tori in the base kill two independent fiber periods, up to finite index.
The connection detects vertical vectors. Every system of pluricanonical ratios
has a vertical kernel wherever it is defined.

The proof uses the problem statement on main. For the question see Esposito and Mistretta,
https://arxiv.org/abs/2406.04139, Conjecture 5.7 with the direction of the inequality
as in the abstract. For background on Fermat covers and quadrics see Darondeau and
Rousseau, https://epiga.episciences.org/13345/pdf. The analysis and topology of the
example are developed below, including the behavior on the branch divisors.
-/

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

/-- Horizontal coordinates in a local trivialization. -/
def hor (z : Coordinates 3) : Coordinates 2 := fun i => z i.castSucc

lemma hor_diff : Differentiable ℂ hor := by
  apply differentiable_pi.mpr
  intro i
  exact differentiable_apply _

/-- Compatibility of adapted local product charts. -/
def Adapted (π : X → Y) : Prop :=
  (∀ a x, x ∈ (chartAt (Coordinates 3) a).source →
    π x ∈ (chartAt (Coordinates 2) (π a)).source ∧
    hor (chartAt (Coordinates 3) a x) = chartAt (Coordinates 2) (π a) (π x)) ∧
  ∀ a b x, x ∈ (chartAt (Coordinates 3) a).source →
    x ∈ (chartAt (Coordinates 3) b).source →
    ∀ z, hor (transitionDerivative (n := 3) a b x z) =
      transitionDerivative (n := 2) (π a) (π b) (π x) (hor z)

def pull (π : X → Y) (P : Y → Coordinates 2 → MvPolynomial (Fin 2) ℂ)
    (a : X) (z : Coordinates 3) : MvPolynomial (Fin 3) ℂ :=
  rename Fin.castSucc (P (π a) (hor z))

lemma hor_target (π : X → Y) (hπ : Adapted π) (a : X) :
    MapsTo hor (chartAt (Coordinates 3) a).target (chartAt (Coordinates 2) (π a)).target := by
  intro z hz
  obtain ⟨hs, he⟩ := hπ.1 a _ ((chartAt (Coordinates 3) a).map_target hz)
  rw [(chartAt (Coordinates 3) a).right_inv hz] at he
  rw [he]
  exact (chartAt (Coordinates 2) (π a)).map_source hs

omit [TopologicalSpace X] [ChartedSpace (Coordinates 3) X] [TopologicalSpace Y]
    [ChartedSpace (Coordinates 2) Y] in
lemma pull_eval (π : X → Y) (P : Y → Coordinates 2 → MvPolynomial (Fin 2) ℂ)
    (a : X) (z w : Coordinates 3) :
    eval w (pull π P a z) = eval (hor w) (P (π a) (hor z)) := by
  rw [pull, eval_rename]
  rfl

lemma pull_symm {π : X → Y} (hπ : Adapted π) {m : ℕ}
    {P : Y → Coordinates 2 → MvPolynomial (Fin 2) ℂ} (hP : IsSymmetricDifferential m P) :
    IsSymmetricDifferential m (pull π P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a z hz
    exact (hP.1 (π a) _ (hor_target π hπ a hz)).rename_isHomogeneous
  · intro a d
    by_cases h : ∃ e : Fin 2 →₀ ℕ, Finsupp.mapDomain Fin.castSucc e = d
    · obtain ⟨e, rfl⟩ := h
      simp only [pull, coeff_rename_mapDomain _ (Fin.castSucc_injective 2)]
      exact (hP.2.1 (π a) e).comp hor_diff.differentiableOn (hor_target π hπ a)
    · have he (z : Coordinates 3) : (pull π P a z).coeff d = 0 :=
        coeff_rename_eq_zero _ _ _ (fun e he => (h ⟨e, he⟩).elim)
      simp only [he]
      exact differentiableOn_const _
  · intro a b x hxa hxb w
    obtain ⟨ha, he⟩ := hπ.1 a x hxa
    obtain ⟨hb, hf⟩ := hπ.1 b x hxb
    rw [pull_eval, pull_eval, he, hf, hπ.2 a b x hxa hxb w]
    exact hP.2.2 _ _ _ ha hb (hor w)

lemma coeff_pow_diff {a : X} {P : X → Coordinates 3 → MvPolynomial (Fin 3) ℂ}
    (hP : IsSymmetricDifferential 1 P) (m : ℕ) (d : Fin 3 →₀ ℕ) :
    DifferentiableOn ℂ (fun z => ((P a z) ^ m).coeff d)
      (chartAt (Coordinates 3) a).target := by
  induction m generalizing d with
  | zero =>
    simp only [pow_zero]
    exact differentiableOn_const _
  | succ m ih =>
    simp only [pow_succ, coeff_mul]
    exact DifferentiableOn.fun_sum (fun i _ => (ih i.1).mul (hP.2.1 a i.2))

lemma power_symm {P : X → Coordinates 3 → MvPolynomial (Fin 3) ℂ}
    (hP : IsSymmetricDifferential 1 P) (m : ℕ) :
    IsSymmetricDifferential m (fun a z => (P a z) ^ m) := by
  refine ⟨fun a z hz => ?_, fun _ d => coeff_pow_diff hP m d, ?_⟩
  · simpa only [one_mul] using (hP.1 a z hz).pow m
  · intro a b x ha hb v
    rw [map_pow, map_pow, hP.2.2 _ _ _ ha hb]

/-- A holomorphic one-form nonvanishing on vertical vectors. -/
def VerticalForm (X : Type u) [TopologicalSpace X] [ChartedSpace (Coordinates 3) X] : Prop :=
  ∃ η : X → Coordinates 3 → MvPolynomial (Fin 3) ℂ,
    IsSymmetricDifferential 1 η ∧
    ∀ a z, z ∈ (chartAt (Coordinates 3) a).target → ∀ v, v ≠ 0 → hor v = 0 →
      eval v (η a z) ≠ 0

lemma weak {π : X → Y} (hπ : Adapted π) (hY : HasWeaklySemiampleCotangent Y 2)
    (hη : VerticalForm X) : HasWeaklySemiampleCotangent X 3 := by
  obtain ⟨m, hm, h⟩ := hY
  refine ⟨m, hm, ?_⟩
  intro a z hz w hw
  by_cases hv : hor w = 0
  · obtain ⟨η, hη, hne⟩ := hη
    refine ⟨_, power_symm hη m, ?_⟩
    rw [map_pow]
    exact pow_ne_zero m (hne a z hz w hw hv)
  · obtain ⟨P, hp, hn⟩ := h (π a) (hor z) (hor_target π hπ a hz) (hor w) hv
    exact ⟨_, pull_symm hπ hp, by rw [pull_eval]; exact hn⟩

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

/-- A fixed vertical tangent direction in adapted coordinates. -/
def vert : Coordinates 3 := fun i => if i = 2 then 1 else 0

lemma vert_ne_zero : vert ≠ 0 := by
  intro h
  have := congrFun h 2
  simp [vert] at this

/-- On a principal elliptic bundle we center all charts over y with the
same base trivialization. Such charts differ by constants along a fixed
fiber. The local coordinates of the additive orbit are affine in t. -/
structure FiberCharts (π : X → Y) : Prop where
  cont : Continuous π
  center : ∀ b y, y ∈ (chartAt (Coordinates 3) b).source → π y = π b →
    LinearMap.det (transitionDerivative (n := 3) b y y).toLinearMap = 1
  flow : ∀ x : X, ∃ γ : ℂ → X, γ 0 = x ∧ (∀ t, π (γ t) = π x) ∧
    ∀ a t, γ t ∈ (chartAt (Coordinates 3) a).source →
      ∀ᶠ s in 𝓝 t, γ s ∈ (chartAt (Coordinates 3) a).source ∧
        chartAt (Coordinates 3) a (γ s) =
          chartAt (Coordinates 3) a (γ t) + (s - t) • vert

def centered (F : X → Coordinates 3 → ℂ) (x : X) : ℂ :=
  F x (chartAt (Coordinates 3) x x)

variable {π : X → Y} {m : ℕ} {F : X → Coordinates 3 → ℂ}

omit [ChartedSpace (Coordinates 2) Y] in
lemma centered_eq (h : FiberCharts π) (hF : IsPluricanonical m F)
    {b y : X} (hy : y ∈ (chartAt (Coordinates 3) b).source) (he : π y = π b) :
    centered F y = F b (chartAt (Coordinates 3) b y) := by
  rw [hF.2 b y y hy (mem_chart_source _ _), h.center b y hy he, one_pow, mul_one]
  rfl

omit [ChartedSpace (Coordinates 2) Y] in
lemma centered_cont (h : FiberCharts π) (hF : IsPluricanonical m F) (y : Y) :
    ContinuousOn (centered F) {x | π x = y} := by
  intro b hb
  change π b = y at hb
  have hc : ContinuousAt (fun x => F b (chartAt (Coordinates 3) b x)) b :=
    ((hF.1 b).continuousOn.continuousAt
      ((chartAt (Coordinates 3) b).open_target.mem_nhds (mem_chart_target _ _))).comp
        ((chartAt (Coordinates 3) b).continuousAt (mem_chart_source _ _))
  apply hc.continuousWithinAt.congr_of_eventuallyEq _ rfl
  have hu := (chartAt (Coordinates 3) b).open_source.mem_nhds (mem_chart_source _ b)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hu, self_mem_nhdsWithin] with x hx hx'
  exact centered_eq h hF hx (Eq.trans hx' hb.symm)

omit [ChartedSpace (Coordinates 2) Y] in
/-- Restricting a pluricanonical section to a translate of the fiber
gives a bounded entire function on the universal cover ℂ. -/
lemma centered_const [CompactSpace X] [T2Space Y] (h : FiberCharts π)
    (hF : IsPluricanonical m F) (x : X) (γ : ℂ → X)
    (h0 : γ 0 = x) (hγ : ∀ t, π (γ t) = π x)
    (haff : ∀ a t, γ t ∈ (chartAt (Coordinates 3) a).source →
      ∀ᶠ s in 𝓝 t, γ s ∈ (chartAt (Coordinates 3) a).source ∧
        chartAt (Coordinates 3) a (γ s) =
          chartAt (Coordinates 3) a (γ t) + (s - t) • vert)
    (t : ℂ) : centered F (γ t) = centered F x := by
  have hd : Differentiable ℂ (fun s => centered F (γ s)) := by
    intro u
    let l := fun s : ℂ => chartAt (Coordinates 3) (γ u) (γ u) + (s - u) • vert
    have hl : DifferentiableAt ℂ l u := by unfold l; fun_prop
    have hm : l u ∈ (chartAt (Coordinates 3) (γ u)).target := by
      simpa only [l, sub_self, zero_smul, add_zero] using mem_chart_target (Coordinates 3) (γ u)
    apply (((hF.1 (γ u)).differentiableAt
      ((chartAt (Coordinates 3) (γ u)).open_target.mem_nhds hm)).comp u hl).congr_of_eventuallyEq
    filter_upwards [haff (γ u) u (mem_chart_source _ _)] with s hs
    rw [centered_eq h hF hs.1 ((hγ s).trans (hγ u).symm), hs.2]
    rfl
  have hK : IsCompact {z | π z = π x} :=
    (isClosed_eq h.cont continuous_const).isCompact
  have hb : Bornology.IsBounded (range fun s => centered F (γ s)) := by
    refine (hK.image_of_continuousOn (centered_cont h hF (π x))).isBounded.subset ?_
    rintro _ ⟨s, rfl⟩
    exact ⟨γ s, hγ s, rfl⟩
  simpa only [h0] using hd.apply_eq_apply_of_bounded hb t 0

variable {π : X → Y} {m : ℕ} {F G : X → Coordinates 3 → ℂ}

lemma ratio_eq (hF : IsPluricanonical m F) (hG : IsPluricanonical m G)
    {a y : X} (hy : y ∈ (chartAt (Coordinates 3) a).source)
    (hn : G a (chartAt (Coordinates 3) a y) ≠ 0) :
    F a (chartAt (Coordinates 3) a y) / G a (chartAt (Coordinates 3) a y) =
      centered F y / centered G y := by
  rw [hG.2 a y y hy (mem_chart_source _ _)] at hn
  rw [hF.2 a y y hy (mem_chart_source _ _), hG.2 a y y hy (mem_chart_source _ _),
    mul_div_mul_right _ _ (right_ne_zero_of_mul hn)]
  rfl

/-- A full-rank differential cannot kill the vertical direction. -/
lemma rank_drop (R : Coordinates 3 → Coordinates 3) (z : Coordinates 3)
    (hc : ∀ᶠ t : ℂ in 𝓝 0, R (z + t • vert) = R z) :
    ¬ Surjective (fderiv ℂ R z) := by
  intro hs
  have hi : Injective (fderiv ℂ R z) :=
    LinearMap.injective_iff_surjective (f := (fderiv ℂ R z).toLinearMap) |>.mpr hs
  apply vert_ne_zero
  apply hi
  rw [map_zero]
  by_cases hd : DifferentiableAt ℂ R z
  · have hl : HasDerivAt (fun t : ℂ => z + t • vert) vert 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℂ)).smul_const vert).const_add z
    have hr : HasFDerivAt R (fderiv ℂ R z) (z + (0 : ℂ) • vert) := by
      simpa using hd.hasFDerivAt
    have ht : HasDerivAt (fun t : ℂ => R (z + t • vert)) 0 0 :=
      (hasDerivAt_const (0 : ℂ) (R z)).congr_of_eventuallyEq hc
    exact (hr.comp_hasDerivAt 0 hl).unique ht
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

omit [ChartedSpace (Coordinates 2) Y] in
lemma ratio_const [CompactSpace X] [T2Space Y] (h : FiberCharts π)
    (hF : IsPluricanonical m F) (hG : IsPluricanonical m G)
    (a : X) (z : Coordinates 3) (hz : z ∈ (chartAt (Coordinates 3) a).target)
    (hn : G a z ≠ 0) :
    ∀ᶠ t : ℂ in 𝓝 0, F a (z + t • vert) / G a (z + t • vert) = F a z / G a z := by
  let x := (chartAt (Coordinates 3) a).symm z
  have hx : x ∈ (chartAt (Coordinates 3) a).source := (chartAt (Coordinates 3) a).map_target hz
  have he : chartAt (Coordinates 3) a x = z := (chartAt (Coordinates 3) a).right_inv hz
  obtain ⟨γ, h0, hγ, haff⟩ := h.flow x
  have hct : ContinuousAt (fun t : ℂ => G a (z + t • vert)) 0 := by
    have hl : ContinuousAt (fun t : ℂ => z + t • vert) 0 := by fun_prop
    have hu : ContinuousAt (G a) (z + (0 : ℂ) • vert) := by
      simp only [zero_smul, add_zero]
      exact (hG.1 a).continuousOn.continuousAt ((chartAt (Coordinates 3) a).open_target.mem_nhds hz)
    exact hu.comp (f := fun t : ℂ => z + t • vert) hl
  have hn' : G a (z + (0 : ℂ) • vert) ≠ 0 := by simpa using hn
  have hstart := ratio_eq hF hG hx (by rwa [he])
  rw [he] at hstart
  have hevent := haff a 0 (h0.symm ▸ hx)
  filter_upwards [hevent, hct.eventually_ne hn'] with t ht ht'
  have het := ht.2
  rw [sub_zero, h0, he] at het
  rw [hstart, ← het, ratio_eq hF hG ht.1 (by rwa [het]),
    centered_const h hF x γ h0 hγ haff, centered_const h hG x γ h0 hγ haff]

omit [ChartedSpace (Coordinates 2) Y] in
theorem not_general [CompactSpace X] [T2Space Y] (h : FiberCharts π) :
    ¬ IsOfGeneralType X 3 := by
  rintro ⟨m, G, F, _, hG, hF, a, z, hz, hn, hs⟩
  apply rank_drop _ z _ hs
  have hall := eventually_all.mpr (fun i => ratio_const h (hF i) hG a z hz hn)
  exact hall.mono (fun _ ht => funext ht)

/-- The remaining geometric input consists of constructing the indicated
bundle. This is a sufficient condition for a counterexample. -/
theorem disproof_of_bundle [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    [SimplyConnectedSpace X] [IsManifold (ComplexModel 3) ω X] [T2Space Y]
    (hπ : Adapted π) (hc : FiberCharts π) (hY : HasWeaklySemiampleCotangent Y 2)
    (hη : VerticalForm X) :
    ¬ (@OMA.S_arxiv_2406_04139.mainStatement.{u}) := by
  intro h
  obtain ⟨x⟩ : Nonempty X := inferInstance
  exact Infinite.false (h 3 X (not_general hc) (weak hπ hY hη) x)

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

def horCLM : Coordinates 3 →L[ℂ] Coordinates 2 :=
  ContinuousLinearMap.pi (fun i : Fin 2 => ContinuousLinearMap.proj i.castSucc)

/-- The chart transition has the Fréchet derivative in the definition
of the problem. No differentiability outside the overlap is used. -/
lemma chart_deriv {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (ComplexModel n) ω M] (a b x : M)
    (ha : x ∈ (chartAt (Coordinates n) a).source)
    (hb : x ∈ (chartAt (Coordinates n) b).source) :
    HasFDerivAt (fun z => chartAt (Coordinates n) b ((chartAt (Coordinates n) a).symm z))
        (transitionDerivative (n := n) a b x) (chartAt (Coordinates n) a x) := by
  let I := ComplexModel n
  have ht : extChartAt I a x ∈ ((extChartAt I a).symm ≫ extChartAt I b).source := by
    refine ⟨(extChartAt I a).map_source (by simpa only [extChartAt_source] using ha), ?_⟩
    change (extChartAt I a).symm (extChartAt I a x) ∈ (extChartAt I b).source
    rw [(extChartAt I a).left_inv (x := x) (by simpa only [extChartAt_source] using ha)]
    simpa only [extChartAt_source] using hb
  have h := contDiffWithinAt_ext_coord_change (I := I) (n := ω) b a ht
  have hu : range ⇑I = univ := range_id
  rw [hu, contDiffWithinAt_univ] at h
  exact (h.differentiableAt (by simp)).hasFDerivAt

/-- It suffices that the projection is coordinate projection in the chosen charts. -/
def ProductCharts (π : X → Y) : Prop :=
  ∀ a x, x ∈ (chartAt (Coordinates 3) a).source →
    π x ∈ (chartAt (Coordinates 2) (π a)).source ∧
    hor (chartAt (Coordinates 3) a x) = chartAt (Coordinates 2) (π a) (π x)

variable {π : X → Y}

lemma ProductCharts.continuous (hp : ProductCharts π) : Continuous π := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hc : ContinuousAt (fun y => hor (chartAt (Coordinates 3) x y)) x :=
    hor_diff.continuous.continuousAt.comp
      ((chartAt (Coordinates 3) x).continuousAt (mem_chart_source _ x))
  have hi := (chartAt (Coordinates 2) (π x)).continuousAt_symm
    (mem_chart_target (Coordinates 2) (π x))
  rw [← (hp x x (mem_chart_source _ x)).2] at hi
  apply (hi.comp (f := fun y => hor (chartAt (Coordinates 3) x y)) hc).congr_of_eventuallyEq
  filter_upwards [(chartAt (Coordinates 3) x).open_source.mem_nhds (mem_chart_source _ _)]
    with y hy
  obtain ⟨hs, he⟩ := hp x y hy
  rw [Function.comp_apply, he, (chartAt (Coordinates 2) (π x)).left_inv hs]

lemma ProductCharts.adapted [IsManifold (ComplexModel 3) ω X] [IsManifold (ComplexModel 2) ω Y]
    (hp : ProductCharts π) : Adapted π := by
  refine ⟨hp, ?_⟩
  intro a b x ha hb v
  obtain ⟨hs, he⟩ := hp a x ha
  have hb' := (hp b x hb).1
  have hx := chart_deriv a b x ha hb
  have hy := chart_deriv (π a) (π b) (π x) hs hb'
  have he' : horCLM (chartAt (Coordinates 3) a x) = chartAt (Coordinates 2) (π a) (π x) := he
  rw [← he'] at hy
  have h1 := horCLM.hasFDerivAt.comp _ hx
  have h2 := hy.comp _ horCLM.hasFDerivAt
  have heq : horCLM ∘ (fun z => chartAt (Coordinates 3) b ((chartAt (Coordinates 3) a).symm z))
      =ᶠ[𝓝 (chartAt (Coordinates 3) a x)]
      (fun z => chartAt (Coordinates 2) (π b) ((chartAt (Coordinates 2) (π a)).symm z)) ∘ horCLM := by
    have hu := (chartAt (Coordinates 3) a).map_source ha
    have hb'' := (chartAt (Coordinates 3) b).open_source.mem_nhds hb
    have hinv := (chartAt (Coordinates 3) a).continuousAt_symm hu
    have hbnear : ∀ᶠ z in 𝓝 (chartAt (Coordinates 3) a x),
        (chartAt (Coordinates 3) a).symm z ∈ (chartAt (Coordinates 3) b).source := by
      exact hinv.preimage_mem_nhds (by rwa [(chartAt (Coordinates 3) a).left_inv ha])
    filter_upwards [(chartAt (Coordinates 3) a).open_target.mem_nhds hu, hbnear] with z hz hz'
    obtain ⟨ht, ht'⟩ := hp a _ ((chartAt (Coordinates 3) a).map_target hz)
    rw [(chartAt (Coordinates 3) a).right_inv hz] at ht'
    change hor _ = chartAt (Coordinates 2) (π b) ((chartAt (Coordinates 2) (π a)).symm (hor z))
    rw [ht', (chartAt (Coordinates 2) (π a)).left_inv ht]
    exact (hp b _ hz').2
  exact DFunLike.congr_fun (h1.unique (h2.congr_of_eventuallyEq heq)) v

/-- When centered above one base point, the chart change is locally
translation by a constant lattice lift. Its derivative is the identity. -/
def CenterTranslations (π : X → Y) : Prop :=
  ∀ b y, y ∈ (chartAt (Coordinates 3) b).source → π y = π b →
    ∃ c : Coordinates 3, ∀ᶠ z in 𝓝 (chartAt (Coordinates 3) b y),
      chartAt (Coordinates 3) y ((chartAt (Coordinates 3) b).symm z) = z + c

omit [ChartedSpace (Coordinates 2) Y] [TopologicalSpace Y] in
lemma center_det (hc : CenterTranslations π) {b y : X}
    (hy : y ∈ (chartAt (Coordinates 3) b).source) (he : π y = π b) :
    LinearMap.det (transitionDerivative (n := 3) b y y).toLinearMap = 1 := by
  obtain ⟨c, ht⟩ := hc b y hy he
  have hd : transitionDerivative (n := 3) b y y = ContinuousLinearMap.id ℂ (Coordinates 3) :=
    (((hasFDerivAt_id _).add_const c).congr_of_eventuallyEq ht).fderiv
  rw [hd]
  exact LinearMap.det_id

/-- In a product chart the connection is dt + α₀ dz₀ + α₁ dz₁. -/
def theta (π : X → Y) (α : Y → Coordinates 2 → Fin 2 → ℂ)
    (a : X) (z : Coordinates 3) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.X 2 + ∑ i : Fin 2,
    MvPolynomial.C (α (π a) (hor z) i) * MvPolynomial.X i.castSucc

omit [TopologicalSpace X] [ChartedSpace (Coordinates 3) X] [TopologicalSpace Y]
    [ChartedSpace (Coordinates 2) Y] in
lemma theta_eval (π : X → Y) (α : Y → Coordinates 2 → Fin 2 → ℂ)
    (a : X) (z v : Coordinates 3) :
    eval v (theta π α a z) =
      v 2 + ∑ i, α (π a) (hor z) i * hor v i := by
  simp [theta, hor]

def ConnectionForms (π : X → Y) (α : Y → Coordinates 2 → Fin 2 → ℂ) : Prop :=
  (∀ a i, DifferentiableOn ℂ (fun z => α a z i) (chartAt (Coordinates 2) a).target) ∧
  ∀ a b x, x ∈ (chartAt (Coordinates 3) a).source →
    x ∈ (chartAt (Coordinates 3) b).source → ∀ v : Coordinates 3,
    let w := transitionDerivative (n := 3) a b x v
    w 2 - v 2 =
      (∑ i, α (π a) (chartAt (Coordinates 2) (π a) (π x)) i * hor v i) -
      (∑ i, α (π b) (chartAt (Coordinates 2) (π b) (π x)) i * hor w i)

lemma connection_vertical_form (hπ : Adapted π)
    {α : Y → Coordinates 2 → Fin 2 → ℂ} (ha : ConnectionForms π α) : VerticalForm X := by
  refine ⟨theta π α, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a z _
    exact (isHomogeneous_X ℂ _).add (IsHomogeneous.sum _ _ _ (fun i _ =>
      (isHomogeneous_X ℂ _).C_mul _))
  · intro a d
    simp only [theta, MvPolynomial.coeff_add, coeff_sum, coeff_C_mul]
    refine (differentiableOn_const _).add (DifferentiableOn.fun_sum ?_)
    intro i _
    exact ((ha.1 (π a) i).comp hor_diff.differentiableOn
        (hor_target π hπ a)).mul (differentiableOn_const _)
  · intro a b x hxa hxb v
    rw [theta_eval, theta_eval, (hπ.1 a _ hxa).2, (hπ.1 b _ hxb).2]
    have he := ha.2 a b x hxa hxb v
    dsimp only at he
    linear_combination -he
  · intro a z _ v hv hh
    rw [theta_eval, hh]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    intro hz
    apply hv
    funext j
    fin_cases j
    · exact congrFun hh 0
    · exact congrFun hh 1
    · exact hz

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

universe w
variable {E : Type w} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- The cocycle convention is addition to the fiber coordinate when
passing from chart i to chart j. -/
structure Cocycle (Y : Type v) [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]
    (E : Type w) [AddCommGroup E] [TopologicalSpace E] where
  g : Y → Y → Y → E
  same : ∀ i y, y ∈ (chartAt (Coordinates 2) i).source → g i i y = 0
  cont : ∀ i j, ContinuousOn (g i j)
    ((chartAt (Coordinates 2) i).source ∩ (chartAt (Coordinates 2) j).source)
  cocycle : ∀ i j k y, y ∈ (chartAt (Coordinates 2) i).source →
    y ∈ (chartAt (Coordinates 2) j).source → y ∈ (chartAt (Coordinates 2) k).source →
    g i j y + g j k y = g i k y

namespace Cocycle

variable (b : Cocycle Y E)

def bundle : FiberBundleCore Y Y E where
  baseSet i := (chartAt (Coordinates 2) i).source
  isOpen_baseSet i := (chartAt (Coordinates 2) i).open_source
  indexAt i := i
  mem_baseSet_at i := mem_chart_source (Coordinates 2) i
  coordChange i j x t := t + b.g i j x
  coordChange_self i x h t := by rw [b.same i x h, add_zero]
  continuousOn_coordChange i j := continuous_snd.continuousOn.add
    ((b.cont i j).comp continuous_fst.continuousOn (fun _ hx => hx.1))
  coordChange_comp i j k x h v := by rw [add_assoc, b.cocycle i j k x h.1.1 h.1.2 h.2]

abbrev Total := b.bundle.TotalSpace

def base : b.Total → Y := fun x => x.proj

def point (y : Y) (e : E) : b.Total := ⟨y, e⟩

def value (x : b.Total) : E := x.2

def coord (a : Y) (x : b.Total) : E := b.value x + b.g (b.base x) a (b.base x)

lemma coord_base (x : b.Total) : b.coord (b.base x) x = b.value x := by
  change b.value x + b.g (b.base x) (b.base x) (b.base x) = _
  rw [b.same _ _ (mem_chart_source _ _), add_zero]

lemma coord_change {a c : Y} {x : b.Total}
    (ha : b.base x ∈ (chartAt (Coordinates 2) a).source)
    (hc : b.base x ∈ (chartAt (Coordinates 2) c).source) :
    b.coord c x = b.coord a x + b.g a c (b.base x) := by
  unfold coord
  rw [add_assoc, b.cocycle _ _ _ _ (mem_chart_source _ _) ha hc]

end Cocycle

/-- Pair the two base coordinates with the fiber coordinate. -/
def pack (z : Coordinates 2) (t : ℂ) : Coordinates 3 := ![z 0, z 1, t]

@[simp] lemma hor_pack (z : Coordinates 2) (t : ℂ) : hor (pack z t) = z := by
  funext i
  fin_cases i <;> rfl

@[simp] lemma last_pack (z : Coordinates 2) (t : ℂ) : pack z t 2 = t := rfl

@[simp] lemma pack_hor (z : Coordinates 3) : pack (hor z) (z 2) = z := by
  funext i
  fin_cases i <;> rfl

lemma pack_add (z : Coordinates 2) (t s : ℂ) :
    pack z (t + s) = pack z t + s • vert := by
  funext i
  fin_cases i <;> simp [pack, vert]

def flatten : (Coordinates 2 × ℂ) ≃ₜ Coordinates 3 where
  toFun p := pack p.1 p.2
  invFun z := (hor z, z 2)
  left_inv p := by simp
  right_inv z := pack_hor z
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (continuous_apply (0 : Fin 2)).comp continuous_fst
    · exact (continuous_apply (1 : Fin 2)).comp continuous_fst
    · exact continuous_snd
  continuous_invFun := hor_diff.continuous.prodMk (continuous_apply _)

/-- The uniformizing homomorphism of an elliptic curve. -/
structure Uniformizer (E : Type w) [AddCommGroup E] [TopologicalSpace E] where
  q : ℂ →+ E
  surj : Surjective q
  cov : IsCoveringMap q

namespace Uniformizer

variable (p : Uniformizer E)

omit [IsTopologicalAddGroup E] in
lemma local_sheet (e : E) : ∃ f : OpenPartialHomeomorph E ℂ, e ∈ f.source ∧ ⇑f.symm = p.q := by
  obtain ⟨z, rfl⟩ := p.surj e
  obtain ⟨f, hf, he⟩ := p.cov.isLocalHomeomorph z
  exact ⟨f.symm, by rw [he]; exact f.map_source hf, he.symm⟩

def log (e : E) : OpenPartialHomeomorph E ℂ := (p.local_sheet e).choose

omit [IsTopologicalAddGroup E] in
lemma mem_log (e : E) : e ∈ (p.log e).source := (p.local_sheet e).choose_spec.1

omit [IsTopologicalAddGroup E] in
lemma log_symm (e : E) : ⇑(p.log e).symm = p.q := (p.local_sheet e).choose_spec.2

omit [IsTopologicalAddGroup E] in
lemma q_log {e y : E} (h : y ∈ (p.log e).source) : p.q (p.log e y) = y := by
  rw [← p.log_symm e]
  exact (p.log e).left_inv h

omit [IsTopologicalAddGroup E] in
lemma log_q {e : E} {t : ℂ} (h : t ∈ (p.log e).target) : p.log e (p.q t) = t := by
  rw [← p.log_symm e]
  exact (p.log e).right_inv h

omit [IsTopologicalAddGroup E] in
lemma local_lift_eq {D : Type*} [TopologicalSpace D] (e : E) {x : D}
    {f : D → ℂ} (hf : ContinuousAt f x) {g : D → E}
    (h : ∀ᶠ z in 𝓝 x, p.q (f z) = g z)
    (hx : f x ∈ (p.log e).target) :
    ∀ᶠ z in 𝓝 x, g z ∈ (p.log e).source ∧ p.log e (g z) = f z := by
  filter_upwards [h, hf.eventually_mem ((p.log e).open_target.mem_nhds hx)] with z hz hz'
  rw [← hz]
  exact ⟨by rw [← p.log_symm e]; exact (p.log e).map_target hz', p.log_q hz'⟩

end Uniformizer

namespace Cocycle
variable (b : Cocycle Y E) (p : Uniformizer E)

/-- Adapted chart using one chosen logarithm at the center. -/
def patch (x : b.Total) : OpenPartialHomeomorph b.Total (Coordinates 3) :=
  ((b.bundle.localTriv (b.base x)).toOpenPartialHomeomorph.trans
    ((chartAt (Coordinates 2) (b.base x)).prod (p.log x.2))).trans
      flatten.toOpenPartialHomeomorph

lemma patch_apply (x y : b.Total) :
    b.patch p x y = pack (chartAt (Coordinates 2) (b.base x) (b.base y))
      (p.log x.2 (b.coord (b.base x) y)) := rfl

lemma patch_source (x y : b.Total) :
    y ∈ (b.patch p x).source ↔
      b.base y ∈ (chartAt (Coordinates 2) (b.base x)).source ∧
        b.coord (b.base x) y ∈ (p.log x.2).source := by
  change (_ ∧ (_ ∧ _)) ∧ True ↔ _
  exact ⟨fun h => h.1.2, fun h => ⟨⟨h.1, h⟩, trivial⟩⟩

abbrev charts : ChartedSpace (Coordinates 3) b.Total where
  atlas := range (b.patch p)
  chartAt := b.patch p
  mem_chart_source x := (b.patch_source p x x).mpr
    ⟨mem_chart_source _ _, by rw [b.coord_base]; exact p.mem_log _⟩
  chart_mem_atlas x := mem_range_self x

lemma projection_charts :
    let _ := b.charts p
    ProductCharts b.base := by
  intro inst a x hx
  refine ⟨((b.patch_source p a x).mp hx).1, ?_⟩
  change hor (b.patch p a x) = _
  rw [b.patch_apply, hor_pack]

end Cocycle

namespace Cocycle
variable (b : Cocycle Y E) (p : Uniformizer E)

def orbit (x : b.Total) (t : ℂ) : b.Total :=
  b.point (b.base x) (b.value x + p.q t)

lemma orbit_zero (x : b.Total) : b.orbit p x 0 = x := by
  rw [orbit, map_zero, add_zero]
  rfl

lemma orbit_coord (x : b.Total) (a : Y) (s t : ℂ) :
    b.coord a (b.orbit p x s) = b.coord a (b.orbit p x t) + p.q (s - t) := by
  change b.value x + p.q s + b.g (b.base x) a (b.base x) =
    b.value x + p.q t + b.g (b.base x) a (b.base x) + p.q (s - t)
  rw [map_sub]
  abel

lemma orbit_affine (x a : b.Total) (t : ℂ)
    (ht : b.orbit p x t ∈ (b.patch p a).source) :
    ∀ᶠ s in 𝓝 t, b.orbit p x s ∈ (b.patch p a).source ∧
      b.patch p a (b.orbit p x s) = b.patch p a (b.orbit p x t) + (s - t) • vert := by
  obtain ⟨hb, hl⟩ := (b.patch_source p a _).mp ht
  let v := fun s : ℂ => b.coord (b.base a) (b.orbit p x s)
  let f := fun s : ℂ => p.log a.2 (v t) + (s - t)
  have hc : ContinuousAt f t := by unfold f; fun_prop
  have he : ∀ᶠ s in 𝓝 t, p.q (f s) = v s := by
    refine Eventually.of_forall fun s => ?_
    have ht' : v t ∈ (p.log a.2).source := hl
    rw [show f s = p.log a.2 (v t) + (s - t) from rfl, map_add, p.q_log ht']
    exact (b.orbit_coord p x _ s t).symm
  have hm : f t ∈ (p.log a.2).target := by
    simpa only [f, sub_self, add_zero] using (p.log a.2).map_source hl
  filter_upwards [p.local_lift_eq a.2 hc he hm] with s hs
  refine ⟨(b.patch_source p a _).mpr ⟨hb, hs.1⟩, ?_⟩
  rw [b.patch_apply, b.patch_apply]
  change pack _ (p.log a.2 (v s)) = _
  rw [hs.2, show f s = p.log a.2 (v t) + (s - t) from rfl, pack_add]
  rfl

omit [IsTopologicalAddGroup E] in
/-- Two lifts through the same covering differ locally by a constant. -/
lemma log_addition {D : Type*} [TopologicalSpace D] (e : E) (x : D)
    (f : D → ℂ) (g : D → E) (hf : ContinuousAt f x)
    (hx : g x ∈ (p.log e).source) (he : ∀ᶠ z in 𝓝 x, p.q (f z) = g z) :
    ∃ c : ℂ, ∀ᶠ z in 𝓝 x, p.log e (g z) = f z + c := by
  let c := p.log e (g x) - f x
  have hq : p.q c = 0 := by
    unfold c
    rw [map_sub, p.q_log hx, he.self_of_nhds, sub_self]
  have hm : f x + c ∈ (p.log e).target := by
    rw [show f x + c = p.log e (g x) by unfold c; abel]
    exact (p.log e).map_source hx
  have hu : ∀ᶠ z in 𝓝 x, p.q (f z + c) = g z := by
    filter_upwards [he] with z hz
    rw [map_add, hq, add_zero, hz]
  exact ⟨c, (p.local_lift_eq e (hf.add continuousAt_const) hu hm).mono fun _ hz => hz.2⟩
end Cocycle

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

universe w
variable {E : Type w} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

namespace Cocycle
variable (b : Cocycle Y E) (p : Uniformizer E)

/-- The gauge transformation for a local primitive of the curvature.
The scalar lift of the transition is only needed as a germ. -/
def Compatible (α : Y → Coordinates 2 → Fin 2 → ℂ) : Prop :=
  (∀ a i, DifferentiableOn ℂ (fun z => α a z i) (chartAt (Coordinates 2) a).target) ∧
  ∀ a d y, y ∈ (chartAt (Coordinates 2) a).source →
    y ∈ (chartAt (Coordinates 2) d).source →
    ∃ L : Coordinates 2 → ℂ,
      ContDiffAt ℂ ω L (chartAt (Coordinates 2) a y) ∧
      (∀ᶠ u in 𝓝 (chartAt (Coordinates 2) a y),
        p.q (L u) = b.g a d ((chartAt (Coordinates 2) a).symm u)) ∧
      ∀ v : Coordinates 2,
        fderiv ℂ L (chartAt (Coordinates 2) a y) v =
          (∑ i, α a (chartAt (Coordinates 2) a y) i * v i) -
          (∑ i, α d (chartAt (Coordinates 2) d y) i *
            transitionDerivative (n := 2) a d y v i)

def shift (a d : Y) (L : Coordinates 2 → ℂ) (c : ℂ) (z : Coordinates 3) : Coordinates 3 :=
  pack (chartAt (Coordinates 2) d ((chartAt (Coordinates 2) a).symm (hor z)))
    (z 2 + L (hor z) + c)

lemma patch_hor (a x : b.Total) :
    hor (b.patch p a x) = chartAt (Coordinates 2) (b.base a) (b.base x) := by
  rw [b.patch_apply, hor_pack]

lemma patch_base {a : b.Total} {z : Coordinates 3} (hz : z ∈ (b.patch p a).target) :
    b.base ((b.patch p a).symm z) = (chartAt (Coordinates 2) (b.base a)).symm (hor z) := by
  have hh := b.patch_hor p a ((b.patch p a).symm z)
  have hy := ((b.patch_source p a _).mp ((b.patch p a).map_target hz)).1
  rw [(b.patch p a).right_inv hz] at hh
  rw [hh, (chartAt (Coordinates 2) (b.base a)).left_inv hy]

lemma last_patch {a x : b.Total} (hx : x ∈ (b.patch p a).source) :
    p.q (b.patch p a x 2) = b.coord (b.base a) x := by
  rw [b.patch_apply, last_pack]
  exact p.q_log ((b.patch_source p a x).mp hx).2

lemma transition_germ {a d x : b.Total}
    (ha : x ∈ (b.patch p a).source) (hd : x ∈ (b.patch p d).source)
    {L : Coordinates 2 → ℂ}
    (hL : ContinuousAt L (chartAt (Coordinates 2) (b.base a) (b.base x)))
    (hlog : ∀ᶠ u in 𝓝 (chartAt (Coordinates 2) (b.base a) (b.base x)),
      p.q (L u) = b.g (b.base a) (b.base d) ((chartAt (Coordinates 2) (b.base a)).symm u)) :
    ∃ c : ℂ, ∀ᶠ z in 𝓝 (b.patch p a x),
      b.patch p d ((b.patch p a).symm z) = shift (b.base a) (b.base d) L c z := by
  let z₀ := b.patch p a x
  let y := (b.patch p a).symm
  have h₀ : y z₀ = x := (b.patch p a).left_inv ha
  have ht : z₀ ∈ (b.patch p a).target := (b.patch p a).map_source ha
  have hnear : ∀ᶠ z in 𝓝 z₀, z ∈ (b.patch p a).target ∧ y z ∈ (b.patch p d).source := by
    exact (eventually_mem_set.mpr ((b.patch p a).open_target.mem_nhds ht)).and
      (((b.patch p a).continuousAt_symm ht).eventually_mem
        ((b.patch p d).open_source.mem_nhds (show y z₀ ∈ _ by rwa [h₀])))
  let f := fun z : Coordinates 3 => z 2 + L (hor z)
  let g := fun z => b.coord (b.base d) (y z)
  have hs : g z₀ ∈ (p.log d.2).source := by
    unfold g
    rw [h₀]
    exact ((b.patch_source p d x).mp hd).2
  rw [← b.patch_hor p a x] at hL hlog
  have hc : ContinuousAt f z₀ :=
    (continuous_apply _).continuousAt.add (hL.comp (f := hor) hor_diff.continuous.continuousAt)
  have he : ∀ᶠ z in 𝓝 z₀, p.q (f z) = g z := by
    filter_upwards [hnear, hor_diff.continuous.continuousAt.eventually hlog] with z hz hz'
    have hya : y z ∈ (b.patch p a).source := (b.patch p a).map_target hz.1
    have hl := b.last_patch p hya
    rw [show b.patch p a (y z) = z from (b.patch p a).right_inv hz.1] at hl
    have hy : b.base (y z) = _ := b.patch_base p hz.1
    unfold f g
    rw [map_add, hz', hl, ← hy]
    exact (b.coord_change ((b.patch_source p a _).mp hya).1
      ((b.patch_source p d _).mp hz.2).1).symm
  obtain ⟨c, hc'⟩ := log_addition p d.2 z₀ f g hc hs he
  refine ⟨c, ?_⟩
  filter_upwards [hc', hnear] with z hz hz'
  rw [b.patch_apply, b.patch_base p hz'.1]
  exact congrArg (pack _) hz

end Cocycle

namespace Cocycle
variable (b : Cocycle Y E) (p : Uniformizer E)

lemma transition_center :
    let _ := b.charts p
    CenterTranslations b.base := by
  intro inst a y ha he
  have ha' : y ∈ (b.patch p a).source := ha
  have hy : y ∈ (b.patch p y).source := (b.charts p).mem_chart_source y
  have hl : ∀ᶠ u in 𝓝 (chartAt (Coordinates 2) (b.base a) (b.base y)),
      p.q ((fun _ : Coordinates 2 => (0 : ℂ)) u) =
        b.g (b.base a) (b.base y) ((chartAt (Coordinates 2) (b.base a)).symm u) := by
    rw [he]
    filter_upwards [(chartAt (Coordinates 2) (b.base a)).open_target.mem_nhds
      (mem_chart_target _ _)] with u hu
    exact (map_zero p.q).trans (b.same _ _ ((chartAt _ _).map_target hu)).symm
  obtain ⟨c, hc⟩ := b.transition_germ p ha' hy continuousAt_const hl
  refine ⟨c • vert, ?_⟩
  have hu := (b.patch p a).map_source ha'
  filter_upwards [hc, (b.patch p a).open_target.mem_nhds hu] with z hz hz'
  have ht := (b.patch p a).map_target hz'
  have ht' := ((b.patch_source p a _).mp ht).1
  have hf : hor z ∈ (chartAt (Coordinates 2) (b.base a)).target := by
    have hh := b.patch_hor p a ((b.patch p a).symm z)
    rw [(b.patch p a).right_inv hz'] at hh
    rw [hh]
    exact (chartAt (Coordinates 2) (b.base a)).map_source ht'
  change b.patch p y ((b.patch p a).symm z) = _
  rw [hz, shift, he, (chartAt (Coordinates 2) (b.base a)).right_inv hf,
      add_zero, pack_add, pack_hor]

lemma fibers :
    let _ := b.charts p
    FiberCharts b.base := by
  intro inst
  refine ⟨ProductCharts.continuous (b.projection_charts p), ?_, fun x =>
    ⟨b.orbit p x, b.orbit_zero p x, fun _ => rfl, b.orbit_affine p x⟩⟩
  intro a y ha he
  exact center_det (b.transition_center p) ha he

lemma change_smooth [IsManifold (ComplexModel 2) ω Y] (a d y : Y)
    (ha : y ∈ (chartAt (Coordinates 2) a).source)
    (hd : y ∈ (chartAt (Coordinates 2) d).source) :
    ContDiffAt ℂ ω (fun u => chartAt (Coordinates 2) d ((chartAt (Coordinates 2) a).symm u))
      (chartAt (Coordinates 2) a y) := by
  let I := ComplexModel 2
  have ht : extChartAt I a y ∈ ((extChartAt I a).symm ≫ extChartAt I d).source := by
    refine ⟨(extChartAt I a).map_source (by simpa only [extChartAt_source] using ha), ?_⟩
    change (extChartAt I a).symm (extChartAt I a y) ∈ (extChartAt I d).source
    rw [(extChartAt I a).left_inv (x := y) (by simpa only [extChartAt_source] using ha)]
    simpa only [extChartAt_source] using hd
  have h := contDiffWithinAt_ext_coord_change (I := I) (n := ω) d a ht
  have hu : range ⇑I = univ := range_id
  rw [hu, contDiffWithinAt_univ] at h
  exact h

lemma shift_smooth [IsManifold (ComplexModel 2) ω Y] {a d y : Y}
    (ha : y ∈ (chartAt (Coordinates 2) a).source)
    (hd : y ∈ (chartAt (Coordinates 2) d).source) {L : Coordinates 2 → ℂ}
    (hL : ContDiffAt ℂ ω L (chartAt (Coordinates 2) a y)) (c : ℂ)
    {z : Coordinates 3} (hz : hor z = chartAt (Coordinates 2) a y) :
    ContDiffAt ℂ ω (shift a d L c) z := by
  have h₀ : ContDiffAt ℂ ω hor z := horCLM.contDiff.contDiffAt
  have hu := change_smooth a d y ha hd
  rw [← hz] at hL hu
  have h₁ := hu.comp z h₀
  have h₂ : ContDiffAt ℂ ω (fun w : Coordinates 3 => w 2 + L (hor w) + c) z :=
    (((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).contDiff.contDiffAt).add
      (hL.comp z h₀)).add contDiffAt_const
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact contDiffAt_pi.mp h₁ 0
  · exact contDiffAt_pi.mp h₁ 1
  · exact h₂

lemma manifold [IsManifold (ComplexModel 2) ω Y]
    {α : Y → Coordinates 2 → Fin 2 → ℂ} (ha : b.Compatible p α) :
    let _ := b.charts p
    IsManifold (ComplexModel 3) ω b.Total := by
  intro inst
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, rfl⟩ ⟨d, rfl⟩ z hz
  have ht : z ∈ (b.patch p a).target := hz.1.1
  let x := (b.patch p a).symm z
  have hx : x ∈ (b.patch p a).source := (b.patch p a).map_target ht
  have hd : x ∈ (b.patch p d).source := hz.1.2
  have h₁ := ((b.patch_source p a x).mp hx).1
  have h₂ := ((b.patch_source p d x).mp hd).1
  obtain ⟨L, hL, hl, _⟩ := ha.2 _ _ _ h₁ h₂
  obtain ⟨c, hc⟩ := b.transition_germ p hx hd hL.continuousAt hl
  have hh := b.patch_hor p a x
  have he : b.patch p a x = z := (b.patch p a).right_inv ht
  rw [he] at hc hh
  exact ((shift_smooth h₁ h₂ hL c hh).congr_of_eventuallyEq hc).contDiffWithinAt

end Cocycle

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

universe w
variable {E : Type w} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

namespace Cocycle
variable (b : Cocycle Y E) (p : Uniformizer E)

/-- Pull the local gauge law through the chosen logarithm charts. -/
lemma connection [IsManifold (ComplexModel 2) ω Y]
    {α : Y → Coordinates 2 → Fin 2 → ℂ} (ha : b.Compatible p α) :
    let _ := b.charts p
    ConnectionForms b.base α := by
  intro inst
  let _ : IsManifold (ComplexModel 3) ω b.Total := b.manifold p ha
  have hp := ProductCharts.adapted (π := b.base) (b.projection_charts p)
  refine ⟨ha.1, ?_⟩
  intro a d x hx hd v
  obtain ⟨h₁, he⟩ := hp.1 a x hx
  have h₂ := (hp.1 d x hd).1
  obtain ⟨L, hL, hl, hder⟩ := ha.2 _ _ _ h₁ h₂
  obtain ⟨c, hc⟩ := b.transition_germ p hx hd hL.continuousAt hl
  let P : Coordinates 3 →L[ℂ] ℂ := ContinuousLinearMap.proj 2
  let z := b.patch p a x
  have h₀ : horCLM z = chartAt (Coordinates 2) (b.base a) (b.base x) := he
  have H := (hL.differentiableAt (by simp)).hasFDerivAt
  rw [← h₀] at H
  have H₁ := (P.hasFDerivAt.add (H.comp z horCLM.hasFDerivAt)).add_const c
  have H₂ := P.hasFDerivAt.comp _ (chart_deriv (n := 3) a d x hx hd)
  have heq : (fun w : Coordinates 3 =>
      P (b.patch p d ((b.patch p a).symm w))) =ᶠ[𝓝 z]
        (fun w => P w + (L ∘ horCLM) w + c) := by
    filter_upwards [hc] with w hw
    rw [hw]
    rfl
  have hv := DFunLike.congr_fun (H₂.unique (H₁.congr_of_eventuallyEq heq)) v
  change transitionDerivative (n := 3) a d x v 2 =
    v 2 + fderiv ℂ L (horCLM z) (hor v) at hv
  rw [h₀, hder] at hv
  dsimp only
  rw [hv, hp.2 a d x hx hd v, add_sub_cancel_left]

end Cocycle

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

universe w
variable {E : Type w} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

namespace Cocycle
variable (b : Cocycle Y E) (p : Uniformizer E)

lemma base_surjective : Surjective b.base :=
  fun y => ⟨b.point y 0, rfl⟩

lemma base_continuous : Continuous b.base :=
  FiberBundle.continuous_proj E b.bundle.Fiber

lemma base_open : IsOpenMap b.base :=
  FiberBundle.isOpenMap_proj E b.bundle.Fiber

lemma local_chart (i : Y) (x : b.Total) :
    (b.bundle.localTriv i).toOpenPartialHomeomorph x = (b.base x, b.coord i x) := rfl

lemma point_continuous (y : Y) : Continuous (b.point y) :=
  b.bundle.continuous_totalSpaceMk y

lemma hausdorff [T2Space Y] [T2Space E] : T2Space b.Total := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro x y hxy
  by_contra hn
  have : NeBot (𝓝 x ⊓ 𝓝 y) := ⟨fun h => hn (disjoint_iff.mpr h)⟩
  have hx : Tendsto id (𝓝 x ⊓ 𝓝 y) (𝓝 x) := tendsto_id.mono_left inf_le_left
  have hy : Tendsto id (𝓝 x ⊓ 𝓝 y) (𝓝 y) := tendsto_id.mono_left inf_le_right
  have he := tendsto_nhds_unique
    ((b.base_continuous.tendsto x).comp hx) ((b.base_continuous.tendsto y).comp hy)
  let e := (b.bundle.localTriv (b.base x)).toOpenPartialHomeomorph
  have hu : x ∈ e.source := mem_chart_source (Coordinates 2) (b.base x)
  have hv : y ∈ e.source := by
    change b.base y ∈ (chartAt (Coordinates 2) (b.base x)).source
    rw [← he]
    exact mem_chart_source _ _
  have hh : e x = e y :=
    tendsto_nhds_unique ((e.continuousAt hu).tendsto.comp hx) ((e.continuousAt hv).tendsto.comp hy)
  exact hxy (e.injOn hu hv hh)

lemma compact [CompactSpace Y] [CompactSpace E] : CompactSpace b.Total := by
  constructor
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro f _
  obtain ⟨y, _, hy⟩ := isCompact_univ.ultrafilter_le_nhds (f.map b.base) (by simp)
  have hb : Tendsto b.base (f : Filter b.Total) (𝓝 y) := hy
  obtain ⟨v, _, hv⟩ := isCompact_univ.ultrafilter_le_nhds (f.map (b.coord y)) (by simp)
  have ht : Tendsto (b.coord y) (f : Filter b.Total) (𝓝 v) := hv
  let e := (b.bundle.localTriv y).toOpenPartialHomeomorph
  have hm : (y,v) ∈ e.target := ⟨mem_chart_source (Coordinates 2) y, trivial⟩
  have hc : Tendsto e (f : Filter b.Total) (𝓝 (y,v)) := hb.prodMk_nhds ht
  have hcomp := (e.continuousAt_symm hm).tendsto.comp hc
  refine ⟨e.symm (y,v), mem_univ _, ?_⟩
  suffices Tendsto id (f : Filter b.Total) (𝓝 (e.symm (y,v))) from this
  apply hcomp.congr'
  filter_upwards [hb.eventually ((chartAt (Coordinates 2) y).open_source.eventually_mem
    (mem_chart_source _ y))] with x hx
  exact e.left_inv hx

lemma connected [ConnectedSpace Y] [ConnectedSpace E] : ConnectedSpace b.Total := by
  have : Nonempty b.Total := ⟨b.point (Classical.arbitrary Y) 0⟩
  refine { toNonempty := this, toPreconnectedSpace := ?_ }
  apply preconnectedSpace_iff_clopen.mpr
  intro s hs
  rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl h
  right
  have hfull (v : b.Total) (hv : v ∈ s) (w : b.Total) (he : b.base v = b.base w) :
      w ∈ s := by
    have hc : IsClopen ((b.point (b.base v)) ⁻¹' s) := hs.preimage (b.point_continuous _)
    have hne : ((b.point (b.base v)) ⁻¹' s).Nonempty := ⟨b.value v, hv⟩
    have h := hc.eq_univ hne
    rw [he] at h
    have hw : b.value w ∈ (b.point (b.base w)) ⁻¹' s := h.symm ▸ mem_univ _
    exact hw
  have hcomp : (b.base '' s)ᶜ = b.base '' sᶜ := by
    ext y
    obtain ⟨v, rfl⟩ := b.base_surjective y
    constructor
    · exact fun h => ⟨v, fun hv => h ⟨v, hv, rfl⟩, rfl⟩
    · rintro ⟨w, hw, hwe⟩ ⟨u, hu, hue⟩
      exact hw (hfull u hu w (hue.trans hwe.symm))
  have ho : IsClopen (b.base '' s) :=
    ⟨isOpen_compl_iff.mp (by rw [hcomp]; exact b.base_open _ hs.isClosed.isOpen_compl),
      b.base_open _ hs.isOpen⟩
  have hall := ho.eq_univ ⟨b.base x, x, hx, rfl⟩
  apply eq_univ_of_forall
  intro v
  obtain ⟨w, hw, hwe⟩ : b.base v ∈ b.base '' s := by rw [hall]; exact mem_univ _
  exact hfull w hw v hwe
end Cocycle

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

universe w
variable {E : Type w} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

namespace Cocycle
variable (b : Cocycle Y E) (p : Uniformizer E)

/-- Given a compatible holomorphic cocycle, only a finite fundamental
group at one base point is required. The total space and its complex
structure have been constructed above. -/
theorem disproof_of_cocycle [T2Space Y] [ConnectedSpace Y] [CompactSpace Y]
    [IsManifold (ComplexModel 2) ω Y] [T2Space E] [CompactSpace E]
    {α : Y → Coordinates 2 → Fin 2 → ℂ} (ha : b.Compatible p α)
    (hY : HasWeaklySemiampleCotangent Y 2)
    (x : b.Total) (hx : Finite (FundamentalGroup b.Total x)) :
    ¬ (@OMA.S_arxiv_2406_04139.mainStatement.{max v w}) := by
  have : ConnectedSpace E := p.surj.connectedSpace p.cov.continuous
  have : CompactSpace b.Total := b.compact
  have : T2Space b.Total := b.hausdorff
  have : ConnectedSpace b.Total := b.connected
  let _ := b.charts p
  have : SecondCountableTopology b.Total :=
    ChartedSpace.secondCountable_of_sigmaCompact (Coordinates 3) _
  have : IsManifold (ComplexModel 3) ω b.Total := b.manifold p ha
  have hπ := ProductCharts.adapted (π := b.base) (b.projection_charts p)
  have hη := connection_vertical_form hπ (b.connection p ha)
  intro h
  exact Infinite.false (h 3 b.Total (not_general (b.fibers p)) (weak hπ hY hη) x)

end Cocycle

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

universe w
variable {E : Type w} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

namespace Cocycle
variable (b : Cocycle Y E) (p : Uniformizer E)

/-- The action of the elliptic group on each principal fiber. -/
def act (x : b.Total) (v : E) : b.Total := b.point (b.base x) (b.value x + v)

/-- Difference in one fiber. This expression is only used on pairs
over a common base point. -/
def delta (x y : b.Total) : E := b.value x - b.value y

@[simp] lemma base_act (x : b.Total) (v : E) : b.base (b.act x v) = b.base x := rfl
@[simp] lemma value_act (x : b.Total) (v : E) : b.value (b.act x v) = b.value x + v := rfl
@[simp] lemma act_zero (x : b.Total) : b.act x 0 = x := by rw [act, add_zero]; rfl
@[simp] lemma delta_self (x : b.Total) : b.delta x x = 0 := sub_self _

lemma act_delta {x y : b.Total} (h : b.base x = b.base y) : b.act y (b.delta x y) = x := by
  rw [act, delta, add_comm, sub_add_cancel, ← h]
  rfl

lemma coord_act (a : Y) (x : b.Total) (v : E) :
    b.coord a (b.act x v) = b.coord a x + v := by
  simp only [coord, base_act, value_act]
  abel

lemma coord_delta (a : Y) {x y : b.Total} (h : b.base x = b.base y) :
    b.delta x y = b.coord a x - b.coord a y := by
  simp only [coord, h, add_sub_add_right_eq_sub]
  rfl

variable {D : Type*} [TopologicalSpace D] {s : Set D}

lemma cont_coord {i : Y} {x : b.Total} (hx : b.base x ∈ (chartAt (Coordinates 2) i).source) :
    ContinuousAt (b.coord i) x := by
  let e := (b.bundle.localTriv i).toOpenPartialHomeomorph
  have he : x ∈ e.source := hx
  exact continuous_snd.continuousAt.comp (f := ⇑e) (e.continuousAt he)

lemma act_continuous : Continuous (fun t : b.Total × E => b.act t.1 t.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x, v⟩
  let y := b.base x
  let e := (b.bundle.localTriv y).toOpenPartialHomeomorph
  have hx : x ∈ e.source := mem_chart_source (Coordinates 2) y
  let g := fun t : b.Total × E => (b.base t.1, b.coord y t.1 + t.2)
  have ha : ContinuousAt (fun t : b.Total × E => b.coord y t.1) (x,v) :=
    ContinuousAt.comp (g := b.coord y) (f := Prod.fst) (x := (x,v))
      (b.cont_coord (i := y) (x := x) hx) continuous_fst.continuousAt
  have hc : ContinuousAt g (x, v) :=
    (b.base_continuous.comp continuous_fst).continuousAt.prodMk
      (ha.add continuous_snd.continuousAt)
  have hg : g (x,v) ∈ e.target := ⟨mem_chart_source (Coordinates 2) y, trivial⟩
  apply ((e.continuousAt_symm hg).comp (f := g) hc).congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually_mem
    (e.open_source.mem_nhds hx)] with t ht
  have h : b.act t.1 t.2 ∈ e.source := ht
  have hv : g t = e (b.act t.1 t.2) := by
    change (b.base t.1, b.coord y t.1 + t.2) =
      (b.base (b.act t.1 t.2), b.coord y (b.act t.1 t.2))
    rw [base_act, b.coord_act]
  rw [Function.comp_apply, hv, e.left_inv h]

lemma act_on {u : D → b.Total} {f : D → E}
    (hu : ContinuousOn u s) (hf : ContinuousOn f s) :
    ContinuousOn (fun x => b.act (u x) (f x)) s :=
  b.act_continuous.comp_continuousOn (hu.prodMk hf)

lemma delta_on {u v : D → b.Total} (hu : ContinuousOn u s) (hv : ContinuousOn v s)
    (he : ∀ x ∈ s, b.base (u x) = b.base (v x)) :
    ContinuousOn (fun x => b.delta (u x) (v x)) s := by
  intro x hx
  let i := b.base (u x)
  have h₁ : b.base (u x) ∈ (chartAt (Coordinates 2) i).source := mem_chart_source _ _
  have h₂ : b.base (v x) ∈ (chartAt (Coordinates 2) i).source := by rwa [← he x hx]
  have h := ((b.cont_coord h₁).comp_continuousWithinAt (hu x hx)).sub
    ((b.cont_coord h₂).comp_continuousWithinAt (hv x hx))
  apply h.congr_of_eventuallyEq _ (b.coord_delta i (he x hx))
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact b.coord_delta i (he y hy)

end Cocycle

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

universe w
variable {E : Type w} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

namespace Cocycle
variable (b : Cocycle Y E) (p : Uniformizer E)
open scoped unitInterval

/-- Existence of a lift over a closed rectangle in the parameter square.
Outside the rectangle no property is imposed. -/
def LiftRect (H : I × I → Y) (a c d e : I) : Prop :=
  ∃ G : I × I → b.Total, ContinuousOn G (Icc a c ×ˢ Icc d e) ∧
    ∀ z ∈ Icc a c ×ˢ Icc d e, b.base (G z) = H z

variable {b} {H : I × I → Y} {a c d e f : I}

lemma lift_local (b : Cocycle Y E) (hH : Continuous H) (i : Y)
    (hi : ∀ z ∈ Icc a c ×ˢ Icc d e, H z ∈ (chartAt (Coordinates 2) i).source) :
    b.LiftRect H a c d e := by
  let T := (b.bundle.localTriv i).toOpenPartialHomeomorph
  let g := fun z => (H z, (0 : E))
  have hg : MapsTo g (Icc a c ×ˢ Icc d e) T.target := fun z hz => ⟨hi z hz, trivial⟩
  refine ⟨T.symm ∘ g, T.continuousOn_symm.comp (hH.prodMk continuous_const).continuousOn hg, ?_⟩
  intro z hz
  exact congrArg Prod.fst (T.right_inv (hg hz))

lemma LiftRect.flip (h : b.LiftRect H a c d e) :
    b.LiftRect (H ∘ Prod.swap) d e a c := by
  obtain ⟨G, hG, he⟩ := h
  exact ⟨G ∘ Prod.swap, hG.comp continuous_swap.continuousOn (fun _ hz => ⟨hz.2, hz.1⟩),
    fun _ hz => he _ ⟨hz.2, hz.1⟩⟩

lemma LiftRect.glue (hac : a ≤ c) (hcf : c ≤ f)
    (h₁ : b.LiftRect H a c d e) (h₂ : b.LiftRect H c f d e) :
    b.LiftRect H a f d e := by
  obtain ⟨G, hG, h₁⟩ := h₁
  obtain ⟨K, hK, h₂⟩ := h₂
  let s := Icc a c ×ˢ Icc d e
  let t := Icc c f ×ˢ Icc d e
  let r := fun z : I × I => (c, z.2)
  have hc : Continuous r := continuous_const.prodMk continuous_snd
  have hrs : MapsTo r t s := fun z hz => ⟨⟨hac, le_rfl⟩, hz.2⟩
  have hrt : MapsTo r t t := fun z hz => ⟨⟨le_rfl, hcf⟩, hz.2⟩
  let k := fun z => b.act (K z) (b.delta (G (r z)) (K (r z)))
  have ht : ContinuousOn k t :=
    b.act_on hK (b.delta_on (hG.comp hc.continuousOn hrs) (hK.comp hc.continuousOn hrt)
      (fun z hz => (h₁ _ (hrs hz)).trans (h₂ _ (hrt hz)).symm))
  let L := fun z : I × I => if z.1 ≤ c then G z else k z
  have hs : EqOn L G s := fun z hz => if_pos hz.1.2
  have hk : EqOn L k t := by
    rintro ⟨x, y⟩ hz
    by_cases h : x ≤ c
    · have heq : x = c := le_antisymm h hz.1.1
      subst x
      rw [show L (c,y) = G (c,y) from if_pos le_rfl]
      exact (b.act_delta ((h₁ _ (hrs hz)).trans (h₂ _ (hrt hz)).symm)).symm
    · exact if_neg h
  have hu : Icc a f ×ˢ Icc d e ⊆ s ∪ t := by
    intro z hz
    rcases le_total z.1 c with h | h
    · exact Or.inl ⟨⟨hz.1.1, h⟩, hz.2⟩
    · exact Or.inr ⟨⟨h, hz.1.2⟩, hz.2⟩
  refine ⟨L, ((hG.congr hs).union_of_isClosed (ht.congr hk)
    (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)).mono hu, ?_⟩
  intro z hz
  rcases hu hz with h | h
  · rw [hs h]; exact h₁ z h
  · rw [hk h]; exact h₂ z h

lemma LiftRect.glue' (hd : d ≤ e) (he : e ≤ f)
    (h₁ : b.LiftRect H a c d e) (h₂ : b.LiftRect H a c e f) :
    b.LiftRect H a c d f :=
  (LiftRect.glue hd he h₁.flip h₂.flip).flip

end Cocycle

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

universe w
variable {E : Type w} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

namespace Cocycle
variable (b : Cocycle Y E) (p : Uniformizer E)
open scoped unitInterval

/-- Lift an arbitrary parameter square. We take an interval subdivision
small relative to a Lebesgue number, then glue first along columns,
and finally along rows. No local triviality of a parameterized family
of chosen lifts is needed. -/
theorem lift_square (H : I × I → Y) (hH : Continuous H) :
    ∃ G : I × I → b.Total, Continuous G ∧ ∀ z, b.base (G z) = H z := by
  let U := fun i : Y => H ⁻¹' (chartAt (Coordinates 2) i).source
  have ho : ∀ i, IsOpen (U i) := fun i => (chartAt (Coordinates 2) i).open_source.preimage hH
  have hc : (univ : Set (I × I)) ⊆ ⋃ i, U i :=
    fun z _ => mem_iUnion.mpr ⟨H z, mem_chart_source (Coordinates 2) (H z)⟩
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho hc
  obtain ⟨t, h₀, ht, ⟨m, hm⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun i : I => Metric.ball i δ) (fun _ => Metric.isOpen_ball)
      (fun z _ => mem_iUnion.mpr ⟨z, Metric.mem_ball_self hδ⟩)
  have hc₁ (n k : ℕ) : b.LiftRect H (t n) (t (n+1)) (t k) (t (k+1)) := by
    obtain ⟨x, hx⟩ := hsub n
    obtain ⟨y, hy⟩ := hsub k
    obtain ⟨i, hi⟩ := h (x,y) (mem_univ _)
    apply b.lift_local hH i
    intro z hz
    apply hi
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp (hx hz.1)) (Metric.mem_ball.mp (hy hz.2))
  have hc₂ (n k : ℕ) : b.LiftRect H (t n) (t (n+1)) (t 0) (t (k+1)) := by
    induction k with
    | zero => exact hc₁ n 0
    | succ k ih =>
      exact LiftRect.glue' (ht (Nat.zero_le _)) (ht (Nat.le_succ _)) ih (hc₁ n (k+1))
  have hc₃ (n : ℕ) : b.LiftRect H (t 0) (t (n+1)) (t 0) (t (m+1)) := by
    induction n with
    | zero => exact hc₂ 0 m
    | succ n ih =>
      exact LiftRect.glue (ht (Nat.zero_le _)) (ht (Nat.le_succ _)) ih (hc₂ (n+1) m)
  have hd := hc₃ m
  rw [h₀, hm _ (Nat.le_succ m)] at hd
  obtain ⟨G, hG, he⟩ := hd
  have hall (z : I × I) : z ∈ Icc (0:I) 1 ×ˢ Icc (0:I) 1 :=
    ⟨⟨bot_le, le_top⟩, ⟨bot_le, le_top⟩⟩
  exact ⟨G, continuousOn_univ.mp (hG.mono (fun z _ => hall z)), fun z => he z (hall z)⟩
end Cocycle

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

universe w
variable {E : Type w} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

namespace Cocycle
variable (b : Cocycle Y E) (p : Uniformizer E)
open scoped unitInterval

variable {D : Type*} [TopologicalSpace D]

lemma act_of_cont {u : D → b.Total} {f : D → E}
    (hu : Continuous u) (hf : Continuous f) :
    Continuous (fun x => b.act (u x) (f x)) :=
  b.act_continuous.comp (hu.prodMk hf)

lemma delta_of_cont {u v : D → b.Total} (hu : Continuous u) (hv : Continuous v)
    (he : ∀ x, b.base (u x) = b.base (v x)) :
    Continuous (fun x => b.delta (u x) (v x)) :=
  continuousOn_univ.mp (b.delta_on hu.continuousOn hv.continuousOn (fun x _ => he x))

/-- Lift a homotopy of based loops to a homotopy of based loops. The
first correction fixes the initial path, and the two terms in the
second correction fix the endpoints independently. -/
theorem lift_based (x : b.Total) (γ : Path x x)
    (H : (γ.map b.base_continuous).Homotopy (Path.refl (b.base x))) :
    ∃ F : I × I → b.Total, Continuous F ∧ (∀ t, F (0,t) = γ t) ∧
      (∀ s, F (s,0) = x) ∧ (∀ s, F (s,1) = x) ∧ (∀ t, b.base (F (1,t)) = b.base x) := by
  obtain ⟨G, hG, he⟩ := b.lift_square H H.continuous
  let A := fun z : I × I => b.act (G z) (b.delta (γ z.2) (G (0,z.2)))
  have ha (t : I) : b.base (γ t) = b.base (G (0,t)) := by
    rw [he]
    exact (H.apply_zero t).symm
  have hc : Continuous A := b.act_of_cont hG (b.delta_of_cont (γ.continuous.comp continuous_snd)
    (hG.comp (continuous_const.prodMk continuous_snd)) (fun z => ha z.2))
  have h₀ (t : I) : A (0,t) = γ t := b.act_delta (ha t)
  have he₀ (s : I) : b.base x = b.base (A (s,0)) :=
    ((he (s,0)).trans (H.source s)).symm
  have he₁ (s : I) : b.base x = b.base (A (s,1)) :=
    ((he (s,1)).trans (H.target s)).symm
  let U := fun s : I => b.delta x (A (s,0))
  let V := fun s : I => b.delta x (A (s,1))
  have hu : Continuous U :=
    b.delta_of_cont continuous_const (hc.comp (continuous_id.prodMk continuous_const)) he₀
  have hv : Continuous V :=
    b.delta_of_cont continuous_const (hc.comp (continuous_id.prodMk continuous_const)) he₁
  have hu₀ : U 0 = 0 := by simp [U, h₀]
  have hv₀ : V 0 = 0 := by simp [V, h₀]
  let F := fun z : I × I => b.act (A z) (U (z.1 * σ z.2) + V (z.1 * z.2))
  have hF : Continuous F :=
    b.act_of_cont hc ((hu.comp (continuous_fst.mul (unitInterval.continuous_symm.comp continuous_snd))).add
      (hv.comp (continuous_fst.mul continuous_snd)))
  refine ⟨F, hF, ?_, ?_, ?_, ?_⟩
  · intro t; simp [F, h₀, hu₀, hv₀]
  · intro s
    simp only [F, unitInterval.symm_zero, mul_one, mul_zero, hv₀, add_zero]
    exact b.act_delta (he₀ s)
  · intro s
    simp only [F, unitInterval.symm_one, mul_zero, hu₀, zero_add, mul_one]
    exact b.act_delta (he₁ s)
  · intro t
    exact (he (1,t)).trans (H.apply_one t)

end Cocycle

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

universe w
variable {E : Type w} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

namespace Cocycle
variable (b : Cocycle Y E) (p : Uniformizer E)
open scoped unitInterval

/-- For principal abelian bundles the action of the fiber on a point. -/
def orbitMap (x : b.Total) : C(E, b.Total) where
  toFun := b.act x
  continuous_toFun := b.act_of_cont continuous_const continuous_id

/-- Loop in the fiber with the base point in the total space kept explicit. -/
def orbitPath (x : b.Total) (β : Path (0:E) 0) : Path x x where
  toFun t := b.act x (β t)
  continuous_toFun := b.act_of_cont continuous_const β.continuous
  source' := by simp
  target' := by simp

/-- In a simply connected base the classes of loops in one fiber generate
the whole fundamental group. -/
theorem onto_loops [SimplyConnectedSpace Y] (x : b.Total) (γ : Path x x) :
    ∃ β : Path (0:E) 0, γ.Homotopic (b.orbitPath x β) := by
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (γ.map b.base_continuous)
    (Path.refl (b.base x))
  obtain ⟨F, hc, h₀, hl, hr, hf⟩ := b.lift_based x γ H
  let β : Path (0:E) 0 :=
    { toFun := fun t => b.delta (F (1,t)) x
      continuous_toFun := b.delta_of_cont (hc.comp (continuous_const.prodMk continuous_id))
        continuous_const hf
      source' := by simp [hl]
      target' := by simp [hr] }
  refine ⟨β, ⟨{ toFun := F, continuous_toFun := hc, map_zero_left := h₀,
                map_one_left := ?_, prop' := ?_ }⟩⟩
  · intro t
    exact (b.act_delta (hf t)).symm
  · intro s t ht
    rcases ht with (rfl | ht)
    · exact (hl s).trans γ.source.symm
    · obtain rfl : t = 1 := ht
      exact (hr s).trans γ.target.symm

theorem finite_of_orbits [SimplyConnectedSpace Y] (x : b.Total)
    (h : ∀ β : Path (0:E) 0, (b.orbitPath x β).Homotopic (Path.refl x)) :
    Finite (FundamentalGroup b.Total x) := by
  have he (z : Path.Homotopic.Quotient x x) :
      z = Path.Homotopic.Quotient.mk (Path.refl x) := by
    induction z using Path.Homotopic.Quotient.ind with
    | mk γ =>
      obtain ⟨β, hh⟩ := b.onto_loops x γ
      exact Path.Homotopic.Quotient.eq.mpr (hh.trans (h β))
  have hs : Subsingleton (FundamentalGroup b.Total x) :=
    ⟨fun a c => CategoryTheory.End.ext ((he a.toPath).trans (he c.toPath).symm)⟩
  exact Finite.of_subsingleton

end Cocycle

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

universe w
variable {E : Type w} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

namespace Cocycle
variable (b : Cocycle Y E) (p : Uniformizer E)
open scoped unitInterval

/-- The element of the fundamental group represented by a period. -/
def periodPath (x : b.Total) (z : ℂ) (hz : p.q z = 0) : Path x x where
  toFun t := b.act x (p.q ((t:ℝ) • z))
  continuous_toFun := b.act_of_cont continuous_const
    (p.cov.continuous.comp (continuous_subtype_val.smul continuous_const))
  source' := by simp
  target' := by simp [hz]

theorem period_rep (x : b.Total) (β : Path (0:E) 0) :
    ∃ z : ℂ, ∃ hz : p.q z = 0, (b.orbitPath x β).Homotopic (b.periodPath p x z hz) := by
  have he : β.toContinuousMap 0 = p.q 0 := β.source.trans (map_zero p.q).symm
  let L := p.cov.liftPath β.toContinuousMap 0 he
  have hL (s : I) : p.q (L s) = β s :=
    congrFun (p.cov.liftPath_lifts β.toContinuousMap 0 he) s
  have hz : p.q (L 1) = 0 := (hL 1).trans β.target
  let L₀ : Path (0:ℂ) (L 1) :=
    { toFun := L
      continuous_toFun := L.continuous
      source' := p.cov.liftPath_zero β.toContinuousMap 0 he
      target' := rfl }
  let L₁ : Path (0:ℂ) (L 1) :=
    { toFun := fun t => (t:ℝ) • L 1
      continuous_toFun := continuous_subtype_val.smul continuous_const
      source' := by simp
      target' := by simp }
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic L₀ L₁
  refine ⟨L 1, hz, ⟨{ toFun := fun t => b.act x (p.q (H t))
                      continuous_toFun := b.act_of_cont continuous_const
                        (p.cov.continuous.comp H.continuous)
                      map_zero_left := ?_
                      map_one_left := ?_
                      prop' := ?_ }⟩⟩
  · intro t
    rw [H.apply_zero]
    exact congrArg (b.act x) (hL t)
  · intro t
    rw [H.apply_one]
    rfl
  · intro s t ht
    change b.act x (p.q (H (s,t))) = b.act x (β t)
    rcases ht with (rfl | ht)
    · rw [H.source, β.source, map_zero]
    · obtain rfl : t = 1 := ht
      rw [H.target, β.target, hz]

/-- A topological criterion avoiding general homotopy exact sequences. -/
theorem finite_of_periods [SimplyConnectedSpace Y] (x : b.Total)
    (h : ∀ z (hz : p.q z = 0), (b.periodPath p x z hz).Homotopic (Path.refl x)) :
    Finite (FundamentalGroup b.Total x) := by
  apply b.finite_of_orbits x
  intro β
  obtain ⟨z, hz, hβ⟩ := b.period_rep p x β
  exact hβ.trans (h z hz)

end Cocycle

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

open scoped unitInterval

section Square
variable {D : Type*} [TopologicalSpace D] {x : D}

/-- Class of a loop in the fundamental group. -/
def cls (α : Path x x) : FundamentalGroup D x :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α)

lemma cls_eq {α β : Path x x} : cls α = cls β ↔ α.Homotopic β :=
  ⟨fun h => Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath h),
    fun h => congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr h)⟩

lemma cls_trans (α β : Path x x) : cls (α.trans β) = cls β * cls α := rfl
@[simp] lemma cls_refl : cls (Path.refl x) = 1 := rfl

/-- Write a diagonal as the two successive edges, in either order. -/
lemma square_diagonal {F : I × I → D} (hF : Continuous F)
    {α β γ : Path x x} (h₁ : ∀ t, F (t,0) = α t)
    (h₂ : ∀ t, F (1,t) = β t) (h₃ : ∀ t, F (t,t) = γ t) :
    cls γ = cls β * cls α := by
  let d : Path ((0,0) : I × I) (1,1) := Path.id.prod Path.id
  let q : Path ((0,0) : I × I) (1,1) :=
    (Path.id.trans (.refl 1)).prod ((Path.refl 0).trans .id)
  let H : d.Homotopy q :=
    Path.Homotopic.prodHomotopy (Path.Homotopy.transRefl _).symm
      (Path.Homotopy.reflTrans _).symm
  rw [← cls_trans, cls_eq]
  refine ⟨{ toFun := F ∘ H
            continuous_toFun := hF.comp H.continuous
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    rw [comp_apply, H.apply_zero]
    exact h₃ t
  · intro t
    rw [comp_apply, H.apply_one]
    change F ((Path.id.trans (.refl 1)) t, ((Path.refl 0).trans .id) t) = (α.trans β) t
    simp only [Path.trans_apply]
    split_ifs
    · exact h₁ _
    · exact h₂ _
  · intro s t ht
    change (F ∘ H) (s,t) = γ t
    rcases ht with (rfl | ht)
    · rw [comp_apply, H.source]; exact h₃ 0
    · obtain rfl : t = 1 := ht
      rw [comp_apply, H.target]; exact h₃ 1

lemma square_edges {F : I × I → D} (hF : Continuous F)
    {α β γ δ : Path x x} (hb : ∀ t, F (t,0) = α t) (hr : ∀ t, F (1,t) = β t)
    (hl : ∀ t, F (0,t) = γ t) (hu : ∀ t, F (t,1) = δ t) :
    cls β * cls α = cls δ * cls γ := by
  let d : Path x x :=
    { toFun := fun t => F (t,t)
      continuous_toFun := hF.comp (continuous_id.prodMk continuous_id)
      source' := (hb 0).trans α.source
      target' := (hr 1).trans β.target }
  exact (square_diagonal hF hb hr (γ := d) (fun _ => rfl)).symm.trans
    (square_diagonal (F := F ∘ Prod.swap) (hF.comp continuous_swap) hl hu (γ := d) (fun _ => rfl))

end Square

universe w
variable {E : Type w} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

namespace Cocycle
variable (b : Cocycle Y E) (p : Uniformizer E)
open scoped unitInterval

variable {b}

lemma orbit_commute {x : b.Total} (α : Path x x) (β : Path (0:E) 0) :
    cls (b.orbitPath x β) * cls α = cls α * cls (b.orbitPath x β) := by
  let F := fun z : I × I => b.act (α z.1) (β z.2)
  have hc : Continuous F :=
    b.act_of_cont (α.continuous.comp continuous_fst) (β.continuous.comp continuous_snd)
  apply square_edges hc
  · intro t; simp [F]
  · intro t; simp only [F, α.target]; rfl
  · intro t; simp only [F, α.source]; rfl
  · intro t; simp [F]

lemma commute [SimplyConnectedSpace Y] {x : b.Total} (α β : Path x x) :
    cls β * cls α = cls α * cls β := by
  obtain ⟨β', h⟩ := b.onto_loops x β
  rw [cls_eq.mpr h]
  exact orbit_commute α β'

lemma cls_action {x : b.Total} {α γ : Path x x} {β : Path (0:E) 0}
    (h : ∀ t, γ t = b.act (α t) (β t)) :
    cls γ = cls (b.orbitPath x β) * cls α := by
  let F := fun z : I × I => b.act (α z.1) (β z.2)
  have hc : Continuous F :=
    b.act_of_cont (α.continuous.comp continuous_fst) (β.continuous.comp continuous_snd)
  apply square_diagonal hc
  · intro t; simp [F]
  · intro t; simp only [F, α.target]; rfl
  · intro t; exact (h t).symm

/-- A square with a periodic pair of sides and a jump along the
other pair. The boundary relation kills the jump in the total space. -/
theorem torus_jump [SimplyConnectedSpace Y] {S : I × I → b.Total}
    (hc : Continuous S) (hv : ∀ s, S (s,1) = S (s,0)) (β : Path (0:E) 0)
    (hh : ∀ t, S (1,t) = b.act (S (0,t)) (β t)) :
    cls (b.orbitPath (S (0,0)) β) = 1 := by
  let x := S (0,0)
  have hx : S (1,0) = x := by rw [hh, β.source, act_zero]
  let α : Path x x :=
    { toFun := fun s => S (s,0)
      continuous_toFun := hc.comp (continuous_id.prodMk continuous_const)
      source' := rfl
      target' := hx }
  let γ : Path x x :=
    { toFun := fun t => S (0,t)
      continuous_toFun := hc.comp (continuous_const.prodMk continuous_id)
      source' := rfl
      target' := hv 0 }
  let δ : Path x x :=
    { toFun := fun t => S (1,t)
      continuous_toFun := hc.comp (continuous_const.prodMk continuous_id)
      source' := hx
      target' := (hv 1).trans hx }
  have eq : cls δ * cls α = cls α * cls γ :=
    square_edges hc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hv
  rw [← commute α γ] at eq
  have he : cls δ = cls γ := mul_right_cancel eq
  rw [cls_action (b := b) (α := γ) (β := β) (γ := δ) hh] at he
  exact mul_right_cancel (he.trans (one_mul (cls γ)).symm)

end Cocycle

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

universe w
variable {E : Type w} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

namespace Cocycle
variable (b : Cocycle Y E) (p : Uniformizer E)
open scoped unitInterval

/-- Parameter for a path in the Lie algebra from 0 to a period. -/
def along (x : b.Total) (L : I → ℂ) (hL : Continuous L)
    (h₀ : L 0 = 0) (h₁ : p.q (L 1) = 0) : Path x x where
  toFun t := b.act x (p.q (L t))
  continuous_toFun := b.act_of_cont continuous_const (p.cov.continuous.comp hL)
  source' := by simp [h₀]
  target' := by simp [h₁]

lemma along_eq (x : b.Total) (L : I → ℂ) (hL : Continuous L)
    (h₀ : L 0 = 0) (h₁ : p.q (L 1) = 0) :
    cls (b.along p x L hL h₀ h₁) = cls (b.periodPath p x (L 1) h₁) := by
  let L₀ : Path (0:ℂ) (L 1) :=
    { toFun := L
      continuous_toFun := hL
      source' := h₀
      target' := rfl }
  let L₁ : Path (0:ℂ) (L 1) :=
    { toFun := fun t => (t:ℝ) • L 1
      continuous_toFun := continuous_subtype_val.smul continuous_const
      source' := by simp
      target' := by simp }
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic L₀ L₁
  apply cls_eq.mpr
  refine ⟨{ toFun := fun t => b.act x (p.q (H t))
            continuous_toFun := b.act_of_cont continuous_const (p.cov.continuous.comp H.continuous)
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t; rw [H.apply_zero]; rfl
  · intro t; rw [H.apply_one]; rfl
  · intro s t ht
    change b.act x (p.q (H (s,t))) = b.act x (p.q (L t))
    rcases ht with (rfl | ht)
    · rw [H.source, h₀]
    · obtain rfl : t = 1 := ht
      rw [H.target]

/-- The orbit map sends the period lattice onto the fundamental group
of the total space, written additively. -/
def periods (x : b.Total) : p.q.ker →+ Additive (FundamentalGroup b.Total x) where
  toFun z := Additive.ofMul (cls (b.periodPath p x z.val z.property))
  map_zero' := by
    apply congrArg Additive.ofMul
    rw [← cls_refl]
    apply congrArg cls
    apply Path.ext
    funext t
    change b.act x (p.q ((t:ℝ) • (0 : ℂ))) = x
    simp
  map_add' z w := by
    let β : Path (0:E) 0 :=
      { toFun := fun t => p.q ((t:ℝ) • z.val)
        continuous_toFun := p.cov.continuous.comp (continuous_subtype_val.smul continuous_const)
        source' := by simp
        target' := by change p.q ((1:ℝ) • z.val) = 0; rw [one_smul]; exact z.property }
    apply congrArg Additive.ofMul
    change cls (b.periodPath p x (z.val + w.val) _) =
      cls (b.orbitPath x β) * cls (b.periodPath p x w.val w.property)
    apply cls_action
    intro t
    change b.act x (p.q ((t:ℝ) • (z.val+w.val))) =
      b.act (b.act x (p.q ((t:ℝ) • w.val))) (p.q ((t:ℝ) • z.val))
    simp only [smul_add, map_add, act]
    change b.point (b.base x) (b.value x + (p.q ((t:ℝ) • z.val) + p.q ((t:ℝ) • w.val))) =
      b.point (b.base x) (b.value x + p.q ((t:ℝ) • w.val) + p.q ((t:ℝ) • z.val))
    rw [add_right_comm, add_assoc]

theorem periods_surjective [SimplyConnectedSpace Y] (x : b.Total) :
    Surjective (b.periods p x) := by
  intro a
  obtain ⟨γ, he⟩ := Path.Homotopic.Quotient.mk_surjective a.toMul.toPath
  obtain ⟨β, hγ⟩ := b.onto_loops x γ
  obtain ⟨z, hz, hβ⟩ := b.period_rep p x β
  refine ⟨⟨z, hz⟩, ?_⟩
  have hh : cls (b.periodPath p x z hz) = a.toMul := (cls_eq.mpr (hγ.trans hβ)).symm.trans (congrArg FundamentalGroup.fromPath he)
  exact congrArg Additive.ofMul hh

theorem periods_jump [SimplyConnectedSpace Y] {S : I × I → b.Total}
    (hc : Continuous S) (hv : ∀ s, S (s,1) = S (s,0)) (L : I → ℂ)
    (hL : Continuous L) (h₀ : L 0 = 0) (h₁ : p.q (L 1) = 0)
    (hh : ∀ t, S (1,t) = b.act (S (0,t)) (p.q (L t))) :
    b.periods p (S (0,0)) ⟨L 1, h₁⟩ = 0 := by
  let β : Path (0:E) 0 :=
    { toFun := fun t => p.q (L t)
      continuous_toFun := p.cov.continuous.comp hL
      source' := by simp [h₀]
      target' := h₁ }
  apply congrArg Additive.ofMul
  change cls (b.periodPath p (S (0,0)) (L 1) h₁) = 1
  rw [← b.along_eq p _ L hL h₀ h₁]
  exact torus_jump hc hv β hh
end Cocycle

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

namespace Gaussian

abbrev Λ := (Submodule.span ℤ (Set.range Complex.basisOneI)).toAddSubgroup
abbrev E := ℂ ⧸ Λ

def p : Uniformizer E where
  q := QuotientAddGroup.mk' Λ
  surj := QuotientAddGroup.mk'_surjective Λ
  cov := by
    let : DiscreteTopology (Λ : Set ℂ) := inferInstanceAs (DiscreteTopology Λ)
    exact (Λ.isAddQuotientCoveringMap_of_comm DiscreteTopology.isDiscrete).isCoveringMap

lemma mem (z : ℂ) : p.q z = 0 ↔ z ∈ Λ := QuotientAddGroup.eq_zero_iff z

instance compact : CompactSpace E := by
  constructor
  have hc := (ZSpan.fundamentalDomain_isBounded Complex.basisOneI).isCompact_closure.image
    p.cov.continuous
  apply hc.of_isClosed_subset isClosed_univ
  intro u _
  obtain ⟨z, rfl⟩ := p.surj u
  obtain ⟨v, hv, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain Complex.basisOneI z
  refine ⟨v +ᵥ z, subset_closure hv, ?_⟩
  change p.q (v.val + z) = p.q z
  rw [map_add, (mem v.val).mpr v.property, zero_add]

lemma gaussian (z : ℂ) :
    p.q z = 0 ↔ ∃ m n : ℤ, (m:ℂ) + (n:ℂ) * Complex.I = z := by
  have he : Set.range Complex.basisOneI = ({1, Complex.I} : Set ℂ) := by
    ext x
    rw [Set.mem_range, Complex.coe_basisOneI, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [mem]
  change z ∈ Submodule.span ℤ (Set.range Complex.basisOneI) ↔ _
  rw [he, Submodule.mem_span_pair]
  simp only [zsmul_eq_mul, mul_one]

@[simp] lemma q_int (m : ℤ) : p.q m = 0 :=
  (gaussian _).mpr ⟨m, 0, by simp⟩

@[simp] lemma q_I : p.q Complex.I = 0 :=
  (gaussian _).mpr ⟨0, 1, by simp⟩

@[simp] lemma q_one : p.q 1 = 0 := by simpa using q_int 1

lemma q_mul {a b : ℂ} (ha : p.q a = 0) (hb : p.q b = 0) : p.q (a*b) = 0 := by
  obtain ⟨m,n,rfl⟩ := (gaussian _).mp ha
  obtain ⟨r,s,rfl⟩ := (gaussian _).mp hb
  apply (gaussian _).mpr
  refine ⟨m*r-n*s, m*s+n*r, ?_⟩
  push_cast
  linear_combination -(n:ℂ)*(s:ℂ)*Complex.I_sq

end Gaussian

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

namespace Gaussian

def e : p.q.ker := ⟨1,q_one⟩
def i : p.q.ker := ⟨Complex.I,q_I⟩

lemma span (z : p.q.ker) : ∃ m n : ℤ, m • e + n • i = z := by
  obtain ⟨m,n,h⟩ := (gaussian z).mp z.property
  refine ⟨m,n,Subtype.ext ?_⟩
  change m • (1:ℂ) + n • Complex.I = z.val
  simpa only [zsmul_eq_mul, mul_one] using h

lemma finite_multiples {A : Type*} [AddGroup A] (a : A) (d : ℤ)
    (hd : 0 < d) (ha : d • a = 0) : (Set.range (fun n : ℤ => n • a)).Finite := by
  apply ((Set.finite_Ico (0:ℤ) d).image (fun n => n • a)).subset
  rintro _ ⟨m, rfl⟩
  refine ⟨m%d, ⟨Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos _ hd⟩, ?_⟩
  have he := congrArg (fun n : ℤ => n • a) (Int.emod_add_mul_ediv m d)
  simpa only [add_zsmul, mul_comm d, mul_zsmul, ha, smul_zero, add_zero] using he

theorem finite_of_two {A : Type*} [AddGroup A] (φ : p.q.ker →+ A)
    (hφ : Surjective φ) (d : ℤ) (hd : 0 < d)
    (he : φ (d • e) = 0) (hi : φ (d • i) = 0) : Finite A := by
  rw [map_zsmul] at he hi
  have hf := ((finite_multiples _ _ hd he).prod (finite_multiples _ _ hd hi)).image
      (fun z : A × A => z.1 + z.2)
  apply Set.finite_univ_iff.mp
  apply hf.subset
  intro a _
  obtain ⟨z, rfl⟩ := hφ a
  obtain ⟨m,n,rfl⟩ := span z
  exact ⟨(m • φ e, n • φ i), ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩, by simp only [map_add, map_zsmul]⟩

open scoped unitInterval

/-- Attainment of a period via the transition along two opposite
sides of a lifted torus. -/
def Jump (b : Cocycle Y E) (x : b.Total) (z : ℂ) : Prop :=
  ∃ (S : I × I → b.Total) (L : I → ℂ), S (0,0) = x ∧ Continuous S ∧ Continuous L ∧
    L 0 = 0 ∧ L 1 = z ∧ (∀ s, S (s,1) = S (s,0)) ∧
    ∀ t, S (1,t) = b.act (S (0,t)) (p.q (L t))

theorem Jump.zero [SimplyConnectedSpace Y] {b : Cocycle Y E} {x : b.Total} {z : p.q.ker}
    (h : Jump b x z) : b.periods p x z = 0 := by
  obtain ⟨S, L, rfl, hc, hL, h₀, h₁, hv, hh⟩ := h
  have hq : p.q (L 1) = 0 := by rw [h₁]; exact z.property
  have he : z = ⟨L 1,hq⟩ := Subtype.ext h₁.symm
  rw [he]
  exact b.periods_jump p hc hv L hL h₀ hq hh

theorem finite_of_jumps [SimplyConnectedSpace Y] (b : Cocycle Y E) (x : b.Total)
    (d : ℤ) (hd : 0 < d) (h₁ : Jump b x d) (h₂ : Jump b x (d * Complex.I)) :
    Finite (FundamentalGroup b.Total x) := by
  apply finite_of_two (b.periods p x) (b.periods_surjective p x) d hd
  · apply Jump.zero
    change Jump b x (d • (1:ℂ))
    rwa [zsmul_eq_mul, mul_one]
  · apply Jump.zero
    change Jump b x (d • Complex.I)
    rwa [zsmul_eq_mul]

end Gaussian

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

namespace Quartic

/-- The power series simultaneously giving all three primitives. -/
def coeff : ℕ → ℝ
  | 0 => 1
  | n+1 => coeff n * ((4*(n:ℝ)+2)/(4*(n:ℝ)+5))

lemma coeff_pos (n : ℕ) : 0 < coeff n := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    rw [coeff]
    exact mul_pos ih (div_pos (by positivity) (by positivity))

lemma coeff_le (n : ℕ) : coeff n ≤ 1 := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    rw [coeff]
    apply mul_le_one₀ ih (by positivity)
    rw [div_le_one (by positivity)]
    linarith

lemma coeff_succ (n : ℕ) :
    (4*(n:ℂ)+5) * (coeff (n+1):ℂ) = (4*(n:ℂ)+2) * (coeff n:ℂ) := by
  have he : (4*(n:ℝ)+5) * coeff (n+1) = (4*(n:ℝ)+2) * coeff n := by
    rw [coeff]
    have hn : 0 < 4*(n:ℝ)+5 := by positivity
    field_simp
  exact_mod_cast he

def term (n : ℕ) (z : ℂ) : ℂ := (coeff n:ℂ) * z^n
def diffTerm (n : ℕ) (z : ℂ) : ℂ := (coeff n:ℂ) * ((n:ℂ) * z^(n-1))
def h (z : ℂ) := ∑' n : ℕ, term n z

lemma sum_terms {z : ℂ} (hz : ‖z‖ < 1) : Summable (fun n => term n z) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz)
  intro n
  rw [term, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (coeff_pos n), norm_pow]
  exact mul_le_of_le_one_left (by positivity) (coeff_le _)

lemma sum_bound {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    Summable (fun n : ℕ => (n:ℝ) * r^(n-1)) := by
  rw [← summable_nat_add_iff 1]
  have h₁ : Summable (fun n : ℕ => (n:ℝ) * r^n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (r := r) (by rwa [Real.norm_eq_abs, abs_of_pos hr])
  simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, add_mul, one_mul] using
    h₁.add (summable_geometric_of_lt_one hr.le hr')

lemma diff_bound {r : ℝ} (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖diffTerm n z‖ ≤ (n:ℝ) * r^(n-1) := by
  simp only [diffTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (coeff_pos n),
    Complex.norm_natCast, norm_pow]
  exact (mul_le_of_le_one_left (by positivity) (coeff_le _)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity))

lemma sum_diff {z : ℂ} (hz : ‖z‖ < 1) : Summable (fun n => diffTerm n z) := by
  obtain ⟨r, hr, hr'⟩ := exists_between hz
  exact Summable.of_norm_bounded (sum_bound ((norm_nonneg _).trans_lt hr) hr')
    (fun n => diff_bound n hr.le)

lemma h_deriv {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt h (∑' n : ℕ, diffTerm n z) z := by
  obtain ⟨r, hr, hr'⟩ := exists_between hz
  have hp := (norm_nonneg _).trans_lt hr
  have hm : z ∈ Metric.ball (0:ℂ) r := by rwa [Metric.mem_ball, dist_zero_right]
  apply hasDerivAt_tsum_of_isPreconnected (g := term) (g' := diffTerm)
    (sum_bound hp hr') Metric.isOpen_ball (convex_ball _ _).isPreconnected _ _ hm (sum_terms hz) hm
  · intro n u _
    exact (hasDerivAt_pow n u).const_mul _
  · intro n u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    exact diff_bound n hu.le

lemma h_nonzero : h (1/2) ≠ 0 := by
  have hs : Summable (fun n : ℕ => coeff n * (1/2:ℝ)^n) := by
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg (coeff_pos _).le (by positivity))
      _ (summable_geometric_of_lt_one (r := 1/2) (by norm_num) (by norm_num))
    exact fun n => mul_le_of_le_one_left (by positivity) (coeff_le _)
  have he : h (1/2) = ((∑' n : ℕ, coeff n * (1/2:ℝ)^n) : ℝ) := by
    rw [Complex.ofReal_tsum]
    simp only [h, term, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
  rw [he, Ne, Complex.ofReal_eq_zero]
  exact (hs.tsum_pos (fun n => mul_nonneg (coeff_pos _).le (by positivity)) 0
    (by norm_num [coeff])).ne'

end Quartic

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

namespace Quartic

/-- A telescoping proof of the differential equation for h. -/
def scaled (n : ℕ) (z : ℂ) : ℂ := 4*z*diffTerm n z + term n z

lemma scaled_eq (n : ℕ) (z : ℂ) :
    scaled n z = (4*(n:ℂ)+1)*(coeff n:ℂ)*z^n := by
  cases n with
  | zero => simp [scaled, term, diffTerm]
  | succ n =>
    simp only [scaled, term, diffTerm, Nat.add_sub_cancel, pow_succ]
    ring

lemma step (n : ℕ) (z : ℂ) :
    4*z*(1-z)*diffTerm n z + (1-2*z)*term n z = scaled n z - scaled (n+1) z := by
  have he : scaled (n+1) z = (4*(n:ℂ)+2)*(coeff n:ℂ)*z^(n+1) := by
    rw [scaled_eq, Nat.cast_add, Nat.cast_one, show 4*((n:ℂ)+1)+1 = 4*n+5 by ring,
      coeff_succ]
  rw [he, show (4*(n:ℂ)+2)*(coeff n:ℂ)*z^(n+1) = z*(scaled n z+term n z) by
        rw [scaled_eq, term, pow_succ]; ring, scaled]
  ring

lemma h_ode {z : ℂ} (hz : ‖z‖ < 1) : 4*z*(1-z)*deriv h z + (1-2*z)*h z = 1 := by
  have hd := sum_diff hz
  have hf := sum_terms hz
  have hs : Summable (fun n => scaled n z) := (hd.mul_left (4*z)).add hf
  have ht := (summable_nat_add_iff 1).mpr hs
  rw [(h_deriv hz).deriv, h, ← tsum_mul_left, ← tsum_mul_left,
    ← (hd.mul_left (4*z*(1-z))).tsum_add (hf.mul_left (1-2*z))]
  simp_rw [step]
  rw [hs.tsum_sub ht, hs.tsum_eq_zero_add, add_sub_cancel_right]
  simp [scaled, diffTerm, term, coeff]

lemma h_analytic {z : ℂ} (hz : ‖z‖ < 1) : ContDiffAt ℂ ω h z := by
  apply DifferentiableOn.contDiffOn
    (s := {w : ℂ | ‖w‖ < 1})
    (fun _ hw => (h_deriv hw).differentiableAt.differentiableWithinAt)
    (isOpen_lt continuous_norm continuous_const) |>.contDiffAt
  exact (isOpen_lt continuous_norm continuous_const).mem_nhds hz

end Quartic

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

namespace Quartic

inductive Mark
  | left
  | right
  | pole
  deriving DecidableEq

namespace Mark

def dom : Mark → Set ℂ
  | left => {t | ‖t‖ < 1}
  | right => {t | ‖1-t‖ < 1}
  | pole => {t | 1 < ‖2*t-1‖}

def funH : Mark → ℂ → ℂ
  | left => h
  | right => fun t => -h (1-t)
  | pole => fun t => (2*t-1)⁻¹ * h (((2*t-1)⁻¹)^2)

lemma open_dom (a : Mark) : IsOpen a.dom := by
  cases a <;> simp only [dom] <;> apply isOpen_lt <;> fun_prop

lemma norm_sq (t : ℂ) : ‖t‖ ^ 2 = t.re^2 + t.im^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

lemma cover (t : ℂ) : ∃ a : Mark, t ∈ a.dom := by
  by_cases h : ‖t‖ < 1
  · exact ⟨left, h⟩
  by_cases g : ‖1-t‖ < 1
  · exact ⟨right, g⟩
  refine ⟨pole, ?_⟩
  change 1 < ‖2*t-1‖
  have he : ‖2*t-1‖^2 = 2*‖t‖^2 + 2*‖1-t‖^2 - 1 := by
    simp only [norm_sq, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, two_mul, Complex.add_re, Complex.add_im]
    ring
  nlinarith [norm_nonneg (2*t-1)]

lemma inv_bound {t : ℂ} (ht : t ∈ pole.dom) : ‖((2*t-1)⁻¹)^2‖ < 1 := by
  change 1 < ‖2*t-1‖ at ht
  rw [norm_pow, norm_inv]
  exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ ht) (by decide)

lemma denom {t : ℂ} (ht : t ∈ pole.dom) : 2*t-1 ≠ 0 := by
  change 1 < ‖2*t-1‖ at ht
  exact norm_pos_iff.mp (lt_trans zero_lt_one ht)

lemma analytic (a : Mark) {t : ℂ} (ht : t ∈ a.dom) :
    ContDiffAt ℂ ω a.funH t := by
  cases a with
  | left => exact h_analytic ht
  | right =>
    exact ((h_analytic ht).comp t (contDiffAt_const.sub contDiffAt_id)).neg
  | pole =>
    have hu : ContDiffAt ℂ ω (fun z : ℂ => (2*z-1)⁻¹) t :=
      ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const).inv (denom ht)
    have he := (h_analytic (inv_bound ht)).comp (f := fun z : ℂ => (2*z-1)⁻¹ ^ 2) t (hu.pow 2)
    exact hu.mul he

lemma ode (a : Mark) {t : ℂ} (ht : t ∈ a.dom) :
    4*t*(1-t)*deriv a.funH t + (1-2*t)*a.funH t = 1 := by
  cases a with
  | left => exact h_ode ht
  | right =>
    have he := ((h_deriv (z := 1-t) ht).differentiableAt.hasDerivAt.comp t
      ((hasDerivAt_id' t).const_sub 1)).neg
    change 4*t*(1-t)*deriv (fun z => -h (1-z)) t + (1-2*t)*(-h (1-t)) = 1
    erw [he.deriv]
    linear_combination h_ode (z := 1-t) ht
  | pole =>
    have hg := ((((hasDerivAt_id' t).const_mul 2).sub_const 1).inv (denom ht))
    have hu := hg.mul ((h_deriv (inv_bound ht)).differentiableAt.hasDerivAt.comp t (hg.pow 2))
    have hn := denom ht
    simp only [funH]
    erw [hu.deriv]
    simp only [Function.comp_apply, Pi.pow_apply, Pi.inv_apply, Nat.cast_ofNat,
      show (2:ℕ)-1=1 by decide, pow_one]
    have he := h_ode (inv_bound ht)
    generalize h ((2*t-1)⁻¹^2) = u at *
    generalize deriv h ((2*t-1)⁻¹^2) = v at *
    field_simp at he ⊢
    linear_combination he

end Mark
end Quartic

namespace Quartic.Mark

def scale : ℂ := (Real.sqrt 2 : ℝ) / h (1/2)

def gap (a b : Mark) (z : ℂ) : ℂ := z * (1-z) * (scale * (a.funH z - b.funH z))^4

lemma gap_deriv (a b : Mark) {z : ℂ} (ha : z ∈ a.dom) (hb : z ∈ b.dom) :
    HasDerivAt (gap a b) 0 z := by
  have da := ((a.analytic ha).differentiableAt (by simp)).hasDerivAt
  have db := ((b.analytic hb).differentiableAt (by simp)).hasDerivAt
  have hd := ((hasDerivAt_id' z).mul ((hasDerivAt_id' z).const_sub 1)).mul
    (((da.sub db).const_mul scale).pow 4)
  convert hd using 1
  all_goals try rfl
  simp only [Pi.sub_apply, Nat.cast_ofNat, Pi.pow_apply, Pi.mul_apply, show (4:ℕ)-1=3 by decide]
  linear_combination -(scale^4 * (a.funH z - b.funH z)^3) * (a.ode ha - b.ode hb)

lemma gap_const (a b : Mark) (hc : IsPreconnected (a.dom ∩ b.dom))
    {z u : ℂ} (hz : z ∈ a.dom ∩ b.dom) (hu : u ∈ a.dom ∩ b.dom) :
    gap a b z = gap a b u :=
  (a.open_dom.inter b.open_dom).is_const_of_deriv_eq_zero hc
    (fun _ ht => (gap_deriv _ _ ht.1 ht.2).differentiableAt.differentiableWithinAt)
    (fun _ ht => (gap_deriv _ _ ht.1 ht.2).deriv) hz hu

lemma gap_symm (a b : Mark) (z : ℂ) : gap a b z = gap b a z := by
  unfold gap; ring

lemma gap_middle {z : ℂ} (ha : z ∈ left.dom) (hb : z ∈ right.dom) :
    gap left right z = 16 := by
  have hconv : Convex ℝ (left.dom ∩ right.dom) := by
    have hl : left.dom = Metric.ball (0:ℂ) 1 := by ext t; simp [dom]
    have hr : right.dom = Metric.ball (1:ℂ) 1 := by
      ext t; simp [dom, Metric.mem_ball, dist_eq_norm, norm_sub_rev (1:ℂ) t]
    rw [hl, hr]
    exact (convex_ball _ _).inter (convex_ball _ _)
  have hc : (1/2:ℂ) ∈ left.dom ∩ right.dom := by
    simp only [dom, Set.mem_inter_iff, mem_ofPred_eq, show (1:ℂ)-1/2=1/2 by ring]
    norm_num
  rw [gap_const left right hconv.isPreconnected ⟨ha,hb⟩ hc]
  simp only [gap, scale, funH, show (1:ℂ)-1/2=1/2 by ring]
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hn := h_nonzero
  field_simp
  linear_combination 16 * (((Real.sqrt 2 : ℝ) : ℂ)^2 + 2) * hs

end Quartic.Mark

namespace Quartic.Mark

/-- Möbius map taking the open strip 0 < Re(z) < 1/2 onto
the overlap between the power series at zero and at infinity. -/
def flip (z : ℂ) : ℂ := z/(z-1)
def strip : Set ℂ := {z | 0 < z.re} ∩ {z | z.re < 1/2}

lemma flip_inv {z : ℂ} (hz : z ≠ 1) : flip (flip z) = z := by
  have hn := sub_ne_zero.mpr hz
  have he : flip z - 1 = 1/(z-1) := by unfold flip; field_simp; ring
  rw [flip, he, flip]
  field_simp

lemma strip_ne {z : ℂ} (hz : z ∈ strip) : z ≠ 1 := by
  intro he
  subst z
  have t : (1:ℂ).re < 1/2 := hz.2
  norm_num at t

lemma flip_dom {z : ℂ} (hz : z ≠ 1) :
    flip z ∈ left.dom ∩ pole.dom ↔ z ∈ strip := by
  have hn : 0 < ‖z-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have he : 2*flip z - 1 = (z+1)/(z-1) := by
    have := sub_ne_zero.mpr hz
    unfold flip
    field_simp
    ring
  change ‖flip z‖ < 1 ∧ 1 < ‖2*flip z-1‖ ↔ 0 < z.re ∧ z.re < 1/2
  rw [he, flip, norm_div, norm_div, div_lt_one hn, one_lt_div hn, and_comm]
  have h₁ : ‖z+1‖^2 = z.re^2 + z.im^2 + 2*z.re + 1 := by
    rw [norm_sq]; simp; ring
  have h₂ : ‖z-1‖^2 = z.re^2 + z.im^2 - 2*z.re + 1 := by
    rw [norm_sq]; simp; ring
  have h₃ := norm_sq z
  constructor
  · rintro ⟨h, g⟩
    exact ⟨by nlinarith [norm_nonneg (z+1)], by nlinarith [norm_nonneg z]⟩
  · rintro ⟨h, g⟩
    exact ⟨by nlinarith [norm_nonneg (z+1)], by nlinarith [norm_nonneg z]⟩

lemma lp_preconnected : IsPreconnected (left.dom ∩ pole.dom) := by
  have hc : Convex ℝ strip :=
    (convex_halfSpace_gt Complex.reLm.isLinear 0).inter
      (convex_halfSpace_lt Complex.reLm.isLinear (1/2))
  have hd : ContinuousOn flip strip :=
    continuousOn_id.div (continuousOn_id.sub continuousOn_const)
      (fun z hz => sub_ne_zero.mpr (strip_ne hz))
  have he : left.dom ∩ pole.dom = flip '' strip := by
    ext z
    constructor
    · intro hz
      have hn : z ≠ 1 := by
        intro h
        have : ‖z‖ < 1 := hz.1
        simp [h] at this
      have hfn : flip z ≠ 1 := by
        rw [flip, Ne, div_eq_iff (sub_ne_zero.mpr hn), one_mul]
        exact fun h => one_ne_zero (sub_eq_self.mp h.symm)
      exact ⟨flip z, (flip_dom hfn).mp ((flip_inv hn).symm ▸ hz), flip_inv hn⟩
    · rintro ⟨w, hw, rfl⟩
      exact (flip_dom (strip_ne hw)).mpr hw
  rw [he]
  exact hc.isPreconnected.image flip hd

lemma gap_pr_right (z : ℂ) : gap right pole z = gap left pole (1-z) := by
  have he : 2*(1-z)-1 = -(2*z-1) := by ring
  simp only [gap, funH, he, inv_neg, neg_sq]
  ring

lemma reflected {z : ℂ} (ha : z ∈ right.dom) (hb : z ∈ pole.dom) :
    1-z ∈ left.dom ∩ pole.dom := by
  refine ⟨ha, ?_⟩
  change 1 < ‖2*(1-z)-1‖
  rw [show 2*(1-z)-1= -(2*z-1) by ring, norm_neg]
  exact hb

end Quartic.Mark

namespace Quartic.Mark

lemma two_values {k a b : ℂ} (ha : k * a^4 = k * b^4) (hb : k * (a-b)^4 = 16) :
    k * a^4 = 1 ∨ k * a^4 = -4 := by
  have hk : k ≠ 0 := by intro h; rw [h] at hb; norm_num at hb
  have hn : a - b ≠ 0 := by intro h; rw [h] at hb; norm_num at hb
  have hf : (a-b)*((a+b)*(a^2+b^2)) = 0 := by
    linear_combination mul_left_cancel₀ hk ha
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left hn) with h | h
  · left
    obtain rfl : a = -b := eq_neg_of_add_eq_zero_left h
    linear_combination hb / 16
  · right
    have he : (a-b)^4 = -4*a^4 := by
      linear_combination (5*a^2 - 4*a*b + b^2)*h
    rw [he] at hb
    linear_combination -hb / 4

def triple : ℂ := 1/2 + 3/4*Complex.I

lemma triple_mem : triple ∈ left.dom ∩ right.dom ∧ triple ∈ pole.dom := by
  change (‖triple‖ < 1 ∧ ‖1-triple‖ < 1) ∧ 1 < ‖2*triple-1‖
  have he : ‖triple‖^2 = 13/16 ∧ ‖1-triple‖^2 = 13/16 ∧ ‖2*triple-1‖^2 = 9/4 := by
    simp only [norm_sq, triple]
    norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  exact ⟨⟨by nlinarith [norm_nonneg triple, he.1],
    by nlinarith [norm_nonneg (1-triple), he.2.1]⟩,
    by nlinarith [norm_nonneg (2*triple-1), he.2.2]⟩

lemma gap_pole {z : ℂ} (ha : z ∈ left.dom) (hb : z ∈ pole.dom) :
    gap left pole z = 1 ∨ gap left pole z = -4 := by
  obtain ⟨⟨hl,hr⟩,hp⟩ := triple_mem
  rw [gap_const left pole lp_preconnected ⟨ha,hb⟩ ⟨hl,hp⟩]
  have he : gap left pole triple = gap right pole triple := by
    rw [gap_pr_right]
    exact gap_const _ _ lp_preconnected ⟨hl,hp⟩ (reflected hr hp)
  apply two_values (k := triple * (1-triple)) (a := scale*(left.funH triple-pole.funH triple))
    (b := scale*(right.funH triple-pole.funH triple)) he
  rw [show scale*(left.funH triple-pole.funH triple) -
      scale*(right.funH triple-pole.funH triple) = scale*(left.funH triple-right.funH triple)
    by ring]
  exact gap_middle hl hr

/-- All branch jumps become Gaussian integers under the common
normalization. First we bound their fourth powers. -/
lemma gap_values {a b : Mark} {t : ℂ} (ha : t ∈ a.dom) (hb : t ∈ b.dom) :
    gap a b t = 0 ∨ gap a b t = 16 ∨ gap a b t = 1 ∨ gap a b t = -4 := by
  cases a <;> cases b
  · left; simp [gap]
  · exact Or.inr (Or.inl (gap_middle ha hb))
  · exact Or.inr (Or.inr (gap_pole ha hb))
  · rw [gap_symm]; exact Or.inr (Or.inl (gap_middle hb ha))
  · left; simp [gap]
  · rw [gap_pr_right]; exact Or.inr (Or.inr
      (gap_pole (reflected ha hb).1 (reflected ha hb).2))
  · rw [gap_symm]; exact Or.inr (Or.inr (gap_pole hb ha))
  · rw [gap_symm, gap_pr_right]; exact Or.inr (Or.inr
      (gap_pole (reflected hb ha).1 (reflected hb ha).2))
  · left; simp [gap]

end Quartic.Mark

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

namespace Quartic

abbrev Pair := ℂ × ℂ
abbrev Quad := Pair × Pair

def sum4 (z : Pair) : ℂ := z.1^4 + z.2^4
def diff4 (z : Pair) : ℂ := z.1^4 - z.2^4
def area (z v : Pair) : ℂ := z.2*v.1 - z.1*v.2

namespace Mark

def good : Mark → Set Pair
  | left => {z | sum4 z ≠ 0 ∧ ‖z.1^4 / sum4 z‖ < 1}
  | right => {z | sum4 z ≠ 0 ∧ ‖z.2^4 / sum4 z‖ < 1}
  | pole => {z | diff4 z ≠ 0 ∧ ‖sum4 z / diff4 z‖ < 1}

def regular : Mark → Pair → ℂ
  | left => fun z => scale*z.1*z.2 / sum4 z * h (z.1^4 / sum4 z)
  | right => fun z => -scale*z.1*z.2 / sum4 z * h (z.2^4 / sum4 z)
  | pole => fun z => scale*z.1*z.2 / diff4 z * h ((sum4 z / diff4 z)^2)

end Mark

end Quartic

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

namespace Quartic

/-- A choice of local potential on one of the pairs. -/
inductive Gauge
  | pos (a : Mark)
  | neg (a : Mark)
  deriving DecidableEq

def onSurface (z : Quad) : Prop := sum4 z.1 = sum4 z.2

namespace Gauge

open Mark

def valid : Gauge → Set Quad
  | pos a => {z | z.1 ∈ a.good}
  | neg b => {z | z.2 ∈ b.good}

def form : Gauge → Quad → Quad → ℂ
  | pos a => fun z v => scale * a.regular z.1 * area z.2 v.2
  | neg b => fun z v => -scale * b.regular z.2 * area z.1 v.1

def cross (a b : Mark) (z : Quad) : ℂ :=
  sum4 z.1 * a.regular z.1 * b.regular z.2

abbrev D := Coordinates 2
def basisVec (i : Fin 2) : D := Pi.single i 1

def co (g : Gauge) (f : D → Quad) (x : D) (i : Fin 2) : ℂ :=
  g.form (f x) (fderiv ℂ f x (basisVec i))

end Gauge
end Quartic

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

namespace Quartic

lemma sum4_smul (c : ℂ) (z : Pair) : sum4 (c • z) = c^4 * sum4 z := by
  simp only [sum4, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, mul_add]

lemma diff4_smul (c : ℂ) (z : Pair) : diff4 (c • z) = c^4 * diff4 z := by
  simp only [diff4, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, mul_sub]

namespace Mark

lemma regular_smul (a : Mark) {c : ℂ} (hc : c ≠ 0) (z : Pair) :
    a.regular (c • z) = a.regular z / c^2 := by
  have hn := pow_ne_zero 4 hc
  cases a <;> simp only [regular, sum4_smul, diff4_smul, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, mul_pow, mul_div_mul_left _ _ hn] <;> simp only [div_eq_mul_inv,
    mul_inv] <;> field_simp

lemma good_smul (a : Mark) {c : ℂ} (hc : c ≠ 0) (z : Pair) :
    c • z ∈ a.good ↔ z ∈ a.good := by
  have hn := pow_ne_zero 4 hc
  cases a <;> simp only [good, Set.mem_ofPred_eq, sum4_smul, diff4_smul, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, mul_pow, mul_div_mul_left _ _ hn, ne_eq, mul_eq_zero, hn, false_or]

lemma open_good (a : Mark) : IsOpen a.good := by
  have ho (f g : Pair → ℂ) (hf : Continuous f) (hg : Continuous g) :
      IsOpen {z | f z ≠ 0 ∧ ‖g z / f z‖ < 1} := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact (hf.continuousAt.eventually_ne hz.1).and
      (((hg.continuousAt.div hf.continuousAt hz.1).norm).eventually (gt_mem_nhds hz.2))
  have hs : Continuous sum4 := by unfold sum4; fun_prop
  have hd : Continuous diff4 := by unfold diff4; fun_prop
  cases a with
  | left => exact ho sum4 (fun z => z.1^4) hs (continuous_fst.pow 4)
  | right => exact ho sum4 (fun z => z.2^4) hs (continuous_snd.pow 4)
  | pole => exact ho diff4 sum4 hd hs

end Mark

namespace Gauge

lemma open_valid (g : Gauge) : IsOpen g.valid := by
  cases g with
  | pos a => exact a.open_good.preimage continuous_fst
  | neg b => exact b.open_good.preimage continuous_snd

lemma valid_smul (g : Gauge) {c : ℂ} (hc : c ≠ 0) (z : Quad) :
    c • z ∈ g.valid ↔ z ∈ g.valid := by
  cases g with
  | pos a => exact a.good_smul hc z.1
  | neg b => exact b.good_smul hc z.2

lemma cross_smul (a b : Mark) {c : ℂ} (hc : c ≠ 0) (z : Quad) :
    cross a b (c • z) = cross a b z := by
  simp only [cross, Prod.smul_fst, Prod.smul_snd, sum4_smul, Mark.regular_smul _ hc]
  field_simp

end Gauge
end Quartic

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

namespace Gaussian

lemma q_fourth {z w : ℂ} (h : z^4 = w^4) (hw : p.q w = 0) : p.q z = 0 := by
  have he : (z-w)*(z+w)*((z-Complex.I*w)*(z+Complex.I*w)) = 0 := by
    have him : (z-Complex.I*w)*(z+Complex.I*w) = z^2+w^2 := by
      linear_combination -(w^2)*Complex.I_sq
    rw [him]
    linear_combination h
  have hi := q_mul q_I hw
  rcases mul_eq_zero.mp he with h₁ | h₂
  · rcases mul_eq_zero.mp h₁ with h₁ | h₁
    · rwa [sub_eq_zero.mp h₁]
    · rw [eq_neg_of_add_eq_zero_left h₁, map_neg, hw, neg_zero]
  · rcases mul_eq_zero.mp h₂ with h₂ | h₂
    · rwa [sub_eq_zero.mp h₂]
    · rw [eq_neg_of_add_eq_zero_left h₂, map_neg, hi, neg_zero]

lemma q_cases {z : ℂ} (h : z^4 = 0 ∨ z^4 = 16 ∨ z^4 = 1 ∨ z^4 = -4) :
    p.q z = 0 := by
  rcases h with h | h | h | h
  · exact q_fourth (w := 0) (by simpa using h) (map_zero _)
  · exact q_fourth (w := 2) (by norm_num; exact h) (by simpa using q_int 2)
  · exact q_fourth (w := 1) (by simpa using h) q_one
  · refine q_fourth (w := 1+Complex.I) ?_ (by simp)
    rw [h, show (4:ℕ) = 2*2 by decide, pow_mul,
      show (1+Complex.I)^2=2*Complex.I by linear_combination Complex.I_sq]
    linear_combination -4 * Complex.I_sq

end Gaussian

namespace Quartic.Mark
open Gaussian

def primitive (a : Mark) (x y : ℂ) : ℂ := scale * x * y * a.funH (x^4)

lemma integral_jump {a b : Mark} {x y : ℂ} (he : x^4 + y^4 = 1)
    (ha : x^4 ∈ a.dom) (hb : x^4 ∈ b.dom) :
    p.q (a.primitive x y - b.primitive x y) = 0 := by
  have hj : (a.primitive x y - b.primitive x y)^4 = gap a b (x^4) := by
    rw [gap, show 1 - x^4 = y^4 by linear_combination -he]
    unfold primitive; ring
  apply q_cases
  rw [hj]
  exact gap_values ha hb

def logChoice (x : ℂ) : Mark := (cover (x^4)).choose
lemma logChoice_dom (x : ℂ) : x^4 ∈ (logChoice x).dom := (cover (x^4)).choose_spec

def ell (x y : ℂ) : E := p.q ((logChoice x).primitive x y)

lemma ell_eq {x y : ℂ} (he : x^4+y^4=1) {a : Mark} (ha : x^4 ∈ a.dom) :
    ell x y = p.q (a.primitive x y) := by
  have h := integral_jump he (logChoice_dom x) ha
  rwa [map_sub, sub_eq_zero] at h

end Quartic.Mark

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

namespace Quartic
namespace Mark
open Gaussian

lemma good_normal {z : Pair} (hz : sum4 z = 1) (a : Mark) :
    z ∈ a.good ↔ z.1^4 ∈ a.dom := by
  have he : z.2^4 = 1-z.1^4 := by unfold sum4 at hz; linear_combination hz
  have hd : diff4 z = 2*z.1^4-1 := by rw [diff4, he]; ring
  cases a with
  | left => simp [good, dom, hz]
  | right => simp [good, dom, hz, ← he]
  | pole =>
    simp only [good, dom, Set.mem_ofPred_eq, hz, hd, norm_div, norm_one]
    constructor
    · exact fun h => (div_lt_one (norm_pos_iff.mpr h.1)).mp h.2
    · intro h
      have hp := lt_trans zero_lt_one h
      exact ⟨norm_pos_iff.mp hp, (div_lt_one hp).mpr h⟩

lemma regular_normal {z : Pair} (hz : sum4 z = 1) (a : Mark) :
    a.regular z = a.primitive z.1 z.2 := by
  have he : z.2^4 = 1-z.1^4 := by unfold sum4 at hz; linear_combination hz
  have hd : diff4 z = 2*z.1^4-1 := by rw [diff4, he]; ring
  cases a <;> simp only [regular, primitive, funH, hz, hd, he, div_one, one_div]
    <;> try ring

lemma root_sum {z : Pair} {r : ℂ} (hr : r ≠ 0) (he : r^4 = sum4 z) :
    sum4 (r⁻¹ • z) = 1 := by
  rw [sum4_smul, ← he, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hr)]

lemma ell_regular {z : Pair} {r : ℂ} (hr : r ≠ 0) (he : r^4 = sum4 z) {a : Mark}
    (ha : z ∈ a.good) :
    ell (z.1/r) (z.2/r) = p.q (r^2 * a.regular z) := by
  have hs := root_sum hr he
  have hm := (good_normal hs a).mp ((good_smul a (inv_ne_zero hr) z).mpr ha)
  have he' := ell_eq (x := (r⁻¹ • z).1) (y := (r⁻¹ • z).2) hs hm
  rw [← regular_normal hs a, regular_smul a (inv_ne_zero hr) z,
    inv_pow, div_inv_eq_mul, mul_comm (a.regular _)] at he'
  simpa only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_eq_inv_mul] using he'

lemma has_root {s : ℂ} (hs : s ≠ 0) : ∃ r : ℂ, r ≠ 0 ∧ r^4 = s := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq s (show 0 < 4 by decide)
  exact ⟨r, fun h => hs (by rw [← hr, h]; norm_num), hr⟩

lemma exists_good {z : Pair} (hz : sum4 z ≠ 0) : ∃ a : Mark, z ∈ a.good := by
  obtain ⟨r, hr, he⟩ := has_root hz
  obtain ⟨a, ha⟩ := cover ((r⁻¹ • z).1^4)
  exact ⟨a, (good_smul a (inv_ne_zero hr) z).mp ((good_normal (root_sum hr he) a).mpr ha)⟩

lemma pole_of_zero {z : Pair} (hs : sum4 z = 0) {a : Mark} (ha : z ∈ a.good) :
    a = pole := by
  cases a <;> simp_all [good]

lemma pole_valid {z : Pair} (hz : z ≠ 0) (hs : sum4 z = 0) : z ∈ pole.good := by
  have hn : diff4 z ≠ 0 := by
    intro he
    unfold diff4 at he
    unfold sum4 at hs
    have hu : z.1^4 = 0 := by linear_combination (he+hs)/2
    have hv : z.2^4 = 0 := by linear_combination (hs-he)/2
    exact hz (Prod.ext (eq_zero_of_pow_eq_zero hu) (eq_zero_of_pow_eq_zero hv))
  exact ⟨hn, by rw [hs]; simp⟩

lemma period_regular {z : Pair} {a b : Mark} (ha : z ∈ a.good) (hb : z ∈ b.good)
    {r : ℂ} (hr : r ≠ 0) (he : r^4 = sum4 z) :
    p.q (r^2 * (a.regular z - b.regular z)) = 0 := by
  rw [mul_sub, map_sub, ← ell_regular hr he ha, ← ell_regular hr he hb, sub_self]

end Mark
end Quartic

namespace Quartic.Mark
open Gaussian
open scoped unitInterval

lemma ell_continuous :
    ContinuousOn (fun z : Pair => ell z.1 z.2) {z | z.1^4 + z.2^4 = 1} := by
  intro z hz
  obtain ⟨a, ha⟩ := cover (z.1^4)
  have hc : ContinuousAt (fun z : Pair => z.1^4) z := (continuous_fst.pow 4).continuousAt
  have hc' : ContinuousAt (fun z : Pair => p.q (a.primitive z.1 z.2)) z :=
    p.cov.continuous.continuousAt.comp (f := fun z : Pair => a.primitive z.1 z.2)
      (((continuous_const.mul continuous_fst).mul continuous_snd).continuousAt.mul
        ((a.analytic ha).continuousAt.comp (f := fun z : Pair => z.1^4) hc))
  apply hc'.continuousWithinAt.congr_of_eventuallyEq _ (ell_eq hz ha)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (hc.eventually_mem (a.open_dom.mem_nhds ha))] with u hu ha'
  exact ell_eq hu ha'

def root (t : I) : ℂ := ((t.val ^ (4⁻¹ : ℝ) : ℝ) : ℂ)

lemma root_pow (t : I) : (root t)^4 = (t.val:ℂ) := by
  unfold root
  rw [← Complex.ofReal_pow]
  congr 1
  rw [← Real.rpow_mul_natCast t.property.1]
  norm_num

lemma root_cont : Continuous root :=
  Complex.continuous_ofReal.comp (continuous_subtype_val.rpow_const (fun _ => Or.inr (by norm_num)))

lemma edge_eq {c d : ℂ} (hc : c^4=1) (hd : d^4=1) (t : I) :
    (c * root t)^4 + (d * root (σ t))^4 = 1 := by
  rw [mul_pow, mul_pow, hc, hd, root_pow, root_pow]
  change 1 * (t.val:ℂ) + 1 * ((1-t.val:ℝ):ℂ) = _
  push_cast
  ring

lemma switch {c d : ℂ} (hc : c^4=1) (_hd : d^4=1) (t : I) (ht : t.val=1/2) :
    left.primitive (c*root t) (d*root (σ t)) - right.primitive (c*root t) (d*root (σ t)) =
      2*c*d := by
  have hx : (c * root t)^4 = 1/2 := by rw [mul_pow, hc, root_pow, ht]; norm_num
  have he : σ t = t := by
    apply Subtype.ext
    change 1-t.val=t.val
    rw [ht]; norm_num
  have hsq : (Real.sqrt 2:ℝ) * (t.val ^ (4⁻¹:ℝ))^2 = 1 := by
    rw [← Real.rpow_mul_natCast t.property.1, ht, show (4:ℝ)⁻¹*(↑(2:ℕ):ℝ)=1/2 by norm_num,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
    norm_num
  have hs : ((Real.sqrt 2:ℝ):ℂ) * (root t)^2 = 1 := by
    unfold root
    exact_mod_cast hsq
  simp only [primitive, funH, hx, he, scale, show (1:ℂ)-1/2=1/2 by ring]
  have hn := h_nonzero
  field_simp
  linear_combination 2*c*d * hs

end Quartic.Mark

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

namespace Quartic.Mark
open Gaussian
open scoped unitInterval

lemma roots_left {c : ℂ} (hc : c^4=1) (t : I) (ht : t.val ≤ 1/2) :
    (c * root t)^4 ∈ left.dom := by
  rw [mul_pow, hc, root_pow, one_mul]
  change ‖(t.val:ℂ)‖ < 1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.property.1]
  linarith

lemma roots_right {c : ℂ} (hc : c^4=1) (t : I) (ht : 1/2 ≤ t.val) :
    (c * root t)^4 ∈ right.dom := by
  rw [mul_pow, hc, root_pow, one_mul]
  change ‖1-(t.val:ℂ)‖ < 1
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr t.property.2)]
  linarith

lemma edge (c d : ℂ) (hc : c^4=1) (hd : d^4=1) :
    ∃ A : I → ℂ, Continuous A ∧ A 0 = 0 ∧ A 1 = 2*c*d ∧
      ∀ t, p.q (A t) = ell (c * root t) (d * root (σ t)) := by
  let f := fun t => c * root t
  let g := fun t => d * root (σ t)
  have hf : Continuous f := continuous_const.mul root_cont
  have hg : Continuous g := continuous_const.mul (root_cont.comp unitInterval.continuous_symm)
  let F := fun t => left.primitive (f t) (g t)
  let G := fun t => right.primitive (f t) (g t) + 2*c*d
  have hd' (a : Mark) (t : I) (ha : (f t)^4 ∈ a.dom) :
      ContinuousAt (fun s => a.primitive (f s) (g s)) t :=
    (((continuous_const.mul hf).mul hg).continuousAt.mul
      ((a.analytic ha).continuousAt.comp (f := fun s => (f s)^4) (hf.pow 4).continuousAt))
  let A := fun t : I => if t.val ≤ 1/2 then F t else G t
  have hmid (t : I) (h : t.val=1/2) : F t = G t := by
    exact (sub_eq_iff_eq_add'.mp (switch hc hd t h))
  have hA : Continuous A := by
    apply continuous_if_le
    · exact continuous_subtype_val
    · exact continuous_const
    · intro t h
      exact (hd' left t (roots_left hc t h)).continuousWithinAt
    · intro t h
      exact ((hd' right t (roots_right hc t h)).add continuousAt_const).continuousWithinAt
    · exact hmid
  have hq : p.q (2*c*d) = 0 :=
    q_mul (q_mul (by simpa using q_int 2) (q_fourth (w := 1) (by simpa using hc) q_one))
      (q_fourth (w := 1) (by simpa using hd) q_one)
  have hz : root 0 = 0 := eq_zero_of_pow_eq_zero (by simpa using root_pow 0 : (root 0)^4 = 0)
  refine ⟨A,hA,?_,?_,?_⟩
  · norm_num [A, F, f, hz, primitive]
  · norm_num [A, G, g, hz, primitive]
  · intro t
    change p.q (if t.val ≤ 1/2 then F t else G t) = _
    split_ifs with h
    · exact (ell_eq (edge_eq hc hd t) (roots_left hc t h)).symm
    · rw [ell_eq (edge_eq hc hd t) (roots_right hc t (le_of_not_ge h))]
      unfold G
      rw [map_add, hq, add_zero]

end Quartic.Mark

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

namespace Quartic.Gauge

/-- Conditions for descending the Heisenberg transitions to a charted base. -/
structure Law (g : Gauge → Gauge → Quad → Gaussian.E) : Prop where
  same : ∀ (i : Gauge) z, onSurface z → z ∈ i.valid → g i i z = 0
  cocycle : ∀ (i j k : Gauge) z, onSurface z → z ∈ i.valid → z ∈ j.valid → z ∈ k.valid →
    g i j z + g j k z = g i k z
  cont : ∀ i j, ContinuousOn (g i j) {z | onSurface z ∧ z ∈ i.valid ∧ z ∈ j.valid}
  smul : ∀ (i j : Gauge) z, onSurface z → z ∈ i.valid → z ∈ j.valid →
    ∀ c : ℂ, c ≠ 0 → g i j (c • z) = g i j z
  germ : ∀ (i j : Gauge) (f : D → Quad) (x : D), AnalyticAt ℂ f x →
    (∀ᶠ z in 𝓝 x, onSurface (f z)) → f x ∈ i.valid → f x ∈ j.valid →
    ∃ L : D → ℂ, ContDiffAt ℂ ω L x ∧
      (∀ᶠ z in 𝓝 x, Gaussian.p.q (L z) = g i j (f z)) ∧
      ∀ v : D, fderiv ℂ L x v =
        i.form (f x) (fderiv ℂ f x v) - j.form (f x) (fderiv ℂ f x v)

end Quartic.Gauge

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

namespace Quartic
namespace Mark

/-- Select a reference primitive only to trivialize each individual
fiber as a set. No continuity of this choice is needed. -/
def refAt (z : Pair) : Mark := by
  classical
  exact if z ∈ left.good then left else if z ∈ right.good then right else pole

lemma ref_mem {z : Pair} (hz : sum4 z ≠ 0) : z ∈ (refAt z).good := by
  unfold refAt
  split_ifs with h g
  · exact h
  · exact g
  · obtain ⟨a, ha⟩ := exists_good hz
    cases a with
    | left => contradiction
    | right => contradiction
    | pole => exact ha

lemma ref_smul {c : ℂ} (hc : c ≠ 0) (z : Pair) : refAt (c • z) = refAt z := by
  unfold refAt
  by_cases h : z ∈ left.good
  · rw [if_pos ((good_smul left hc z).mpr h), if_pos h]
  rw [if_neg (mt (good_smul left hc z).mp h), if_neg h]
  by_cases g : z ∈ right.good
  · rw [if_pos ((good_smul right hc z).mpr g), if_pos g]
  rw [if_neg (mt (good_smul right hc z).mp g), if_neg g]

end Mark

namespace Gauge

open Gaussian Mark

lemma exists_valid {z : Quad} (hs : onSurface z) (hz : z ≠ 0) : ∃ g : Gauge, z ∈ g.valid := by
  by_cases hn : sum4 z.1 = 0
  · by_cases hf : z.1 = 0
    · have hq : z.2 ≠ 0 := fun h => hz (Prod.ext hf h)
      exact ⟨neg pole, pole_valid hq (Eq.trans (Eq.symm hs) hn)⟩
    · exact ⟨pos pole, pole_valid hf hn⟩
  · exact ⟨pos (refAt z.1), ref_mem hn⟩

/-- Scalar coordinate of a point with central coordinate zero in an
auxiliary Heisenberg frame given by arbitrary logarithms A and B. -/
def theta : Gauge → Quad → ℂ → ℂ → ℂ → ℂ
  | pos a, z, r, A, B => (A-r^2*a.regular z.1)*B
  | neg b, z, r, A, _ => A*(r^2*b.regular z.2)

/-- The reference point is specified by the two reference branches. -/
def origin : Gauge → Quad → ℂ
  | pos a, z => cross (refAt z.1) (refAt z.2) z - cross a (refAt z.2) z
  | neg b, z => cross (refAt z.1) b z

def transition (i j : Gauge) (z : Quad) : E := p.q (origin j z - origin i z)

lemma origin_smul (i : Gauge) (z : Quad) {c : ℂ} (hc : c ≠ 0) :
    origin i (c • z) = origin i z := by
  cases i <;> simp only [origin, Prod.smul_fst, Prod.smul_snd, ref_smul hc, cross_smul _ _ hc]

lemma origin_theta (i : Gauge) (z : Quad) {r : ℂ} (he : r^4 = sum4 z.1) :
    origin i z = theta i z r (r^2*(refAt z.1).regular z.1) (r^2*(refAt z.2).regular z.2) := by
  cases i <;> simp only [origin, cross, theta, ← he] <;> ring

lemma trans_same (i : Gauge) (z : Quad) : transition i i z = 0 := by
  simp [transition]

lemma trans_cocycle (i j k : Gauge) (z : Quad) :
    transition i j z + transition j k z = transition i k z := by
  simp only [transition, ← map_add]
  congr 1
  abel

lemma trans_smul (i j : Gauge) (z : Quad) {c : ℂ} (hc : c ≠ 0) :
    transition i j (c • z) = transition i j z := by
  simp only [transition, origin_smul _ _ hc]

end Gauge
end Quartic

end Cotangent

end

noncomputable section

namespace Cotangent

open Set Filter Function MvPolynomial
open scoped Topology Manifold ContDiff
open OMA.S_arxiv_2406_04139

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates 3) X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates 2) Y]

namespace Quartic.Gauge

open Gaussian Mark

/-- Two elliptic logarithms at an arbitrary point off the divisor. -/
structure Logs (z : Quad) (r A B : ℂ) : Prop where
  ne : r ≠ 0
  fst : r^4 = sum4 z.1
  snd : r^4 = sum4 z.2
  log₁ : p.q A = ell (z.1.1/r) (z.1.2/r)
  log₂ : p.q B = ell (z.2.1/r) (z.2.2/r)

variable {z : Quad} {r A B : ℂ}

lemma Logs.fst_ne (h : Logs z r A B) : sum4 z.1 ≠ 0 :=
  h.fst ▸ pow_ne_zero 4 h.ne
lemma Logs.snd_ne (h : Logs z r A B) : sum4 z.2 ≠ 0 :=
  h.snd ▸ pow_ne_zero 4 h.ne

lemma Logs.left (h : Logs z r A B) {a : Mark} (ha : z.1 ∈ a.good) :
    p.q (A - r^2*a.regular z.1) = 0 := by
  rw [map_sub, h.log₁, ell_regular h.ne h.fst ha, sub_self]

lemma Logs.right (h : Logs z r A B) {b : Mark} (hb : z.2 ∈ b.good) :
    p.q (B - r^2*b.regular z.2) = 0 := by
  rw [map_sub, h.log₂, ell_regular h.ne h.snd hb, sub_self]

lemma Logs.shift (h : Logs z r A B) {i : Gauge} (hi : z ∈ i.valid) :
    p.q (i.theta z r A B) = p.q (origin i z) +
      p.q ((A - r^2 * (refAt z.1).regular z.1) * (r^2 * (refAt z.2).regular z.2)) := by
  rw [← map_add, ← sub_eq_zero, ← map_sub, origin_theta _ _ h.fst]
  have ha := ref_mem h.fst_ne
  have hb := ref_mem h.snd_ne
  cases i with
  | pos a =>
    have hu := q_mul (h.left (a := a) hi) (h.right hb)
    convert hu using 2
    simp only [theta]
    ring
  | neg b =>
    have hv := q_mul (h.left ha) (period_regular (a := b) hi hb h.ne h.snd)
    convert hv using 2
    simp only [theta]
    ring

lemma Logs.transition (h : Logs z r A B) {i j : Gauge} (hi : z ∈ i.valid) (hj : z ∈ j.valid) :
    p.q (i.theta z r A B) + Gauge.transition i j z = p.q (j.theta z r A B) := by
  rw [h.shift hi, h.shift hj, Gauge.transition, map_sub]
  abel

lemma mixed (a b : Mark) (z : Quad) (hs : onSurface z)
    (ha : z ∈ (pos a).valid) (hb : z ∈ (neg b).valid) :
    transition (pos a) (neg b) z = p.q (cross a b z) := by
  by_cases hn : sum4 z.1 = 0
  · simp [transition, origin, cross, hn]
  obtain ⟨r, hr, he⟩ := has_root hn
  have h : Logs z r (r^2*a.regular z.1) (r^2*b.regular z.2) :=
    ⟨hr, he, he.trans hs, (ell_regular hr he (a := a) ha).symm,
      (ell_regular hr (he.trans hs) (a := b) hb).symm⟩
  have ht := h.transition ha hb
  simp only [theta, sub_self, zero_mul, map_zero, zero_add] at ht
  rw [ht, cross, ← he]
  congr 1
  ring

lemma Logs.theta_v (h : Logs z r A B) {i : Gauge} (hi : z ∈ i.valid) {n : ℂ}
    (hn : p.q n = 0) : p.q (i.theta z r A (B+n)) = p.q (i.theta z r A B) := by
  cases i with
  | pos a => rw [theta, mul_add, map_add, q_mul (h.left (a := a) hi) hn, add_zero, theta]
  | neg => rfl

lemma Logs.theta_h (h : Logs z r A B) {i : Gauge} (hi : z ∈ i.valid) {m : ℂ}
    (hm : p.q m = 0) : p.q (i.theta z r (A+m) B) = p.q (i.theta z r A B) + p.q (m*B) := by
  cases i with
  | pos a =>
    rw [theta, theta, add_sub_right_comm, add_mul, map_add]
  | neg b =>
    have hq := q_mul hm (h.right (b := b) hi)
    rw [mul_sub, map_sub, sub_eq_zero] at hq
    rw [theta, theta, add_mul, map_add, hq]

end Quartic.Gauge

end Cotangent

end

/-!
# Symmetric differentials from a diagonal cover

The matrix below sends a pair of column vectors a,b to the coordinates
12 vⱼ Hⱼ(a) − xⱼ Hⱼ(b). At a tangent vector of our cover its kernel
contains (t,w). Multiplication by xⱼ¹¹ turns each row into evaluation
of a quadric, including at the branch divisor.
-/

noncomputable section

namespace Cotangent.Fermat

open Matrix

abbrev I := Fin 5
abbrev J := Fin 17
abbrev D := I ⊕ I
abbrev V := I → ℂ
abbrev W := J → ℂ
abbrev U := D → ℂ
abbrev Arrangement := Matrix J I ℂ
abbrev Frame := Matrix D J ℂ

def joined (a b : V) : U := Sum.elim a b

def top (A : V) : U := joined A 0

def pencil (H : Arrangement) (x v : W) : Matrix J D ℂ :=
  Matrix.of fun j => joined ((12 * v j) • H j) ((-x j) • H j)

def formMatrix (e : D) (L : Frame) (H : Arrangement) (x v : W) (A : V) :
    Matrix D D ℂ :=
  (L * pencil H x v).updateRow e (top A)

def Equations (H : Arrangement) (x v : W) (t w : V) : Prop :=
  ∀ j, H j ⬝ᵥ t = x j ^ 12 ∧ H j ⬝ᵥ w = 12 * x j ^ 11 * v j

def Separates (H : Arrangement) : Prop :=
  ∀ w a t b : V, (∀ j, (H j ⬝ᵥ w) * (H j ⬝ᵥ a) = (H j ⬝ᵥ t) * (H j ⬝ᵥ b)) →
    ∀ A : V, (A ⬝ᵥ w) * (A ⬝ᵥ a) = (A ⬝ᵥ t) * (A ⬝ᵥ b)

variable {H : Arrangement} {x v : W} {t w A B : V}

lemma joined_eta (u : U) : joined (u ∘ Sum.inl) (u ∘ Sum.inr) = u := by
  funext k
  cases k <;> rfl

lemma joined_dot (a b t w : V) :
    joined a b ⬝ᵥ joined t w = a ⬝ᵥ t + b ⬝ᵥ w := by
  simp [dotProduct, Fintype.sum_sum_type, joined]

lemma top_dot (A t w : V) : top A ⬝ᵥ joined t w = A ⬝ᵥ t := by
  rw [top, joined_dot, zero_dotProduct, add_zero]

lemma pencil_apply (H : Arrangement) (x v : W) (a b : V) (j : J) :
    (pencil H x v *ᵥ joined a b) j =
      12 * v j * (H j ⬝ᵥ a) - x j * (H j ⬝ᵥ b) := by
  change joined _ _ ⬝ᵥ joined a b = _
  rw [joined_dot, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

lemma pencil_annihilates (hr : Equations H x v t w) : pencil H x v *ᵥ joined t w = 0 := by
  funext j
  rw [pencil_apply, (hr j).1, (hr j).2, Pi.zero_apply]
  ring

lemma pencil_quadric (hs : Separates H) (hr : Equations H x v t w)
    {a b : V} (hz : pencil H x v *ᵥ joined a b = 0) :
    ∀ C : V, (C ⬝ᵥ w) * (C ⬝ᵥ a) = (C ⬝ᵥ t) * (C ⬝ᵥ b) := by
  apply hs
  intro j
  have hj := congrFun hz j
  rw [pencil_apply, Pi.zero_apply] at hj
  rw [(hr j).1, (hr j).2]
  linear_combination x j ^ 11 * hj

/-- The extra equation A(a) = 0 kills the residual one-dimensional kernel. -/
lemma pencil_kernel_aux (hs : Separates H) (hr : Equations H x v t w)
    (ht : A ⬝ᵥ t = 1) (hw : A ⬝ᵥ w = 0) (hn : w ≠ 0)
    {a b : V} (ha : A ⬝ᵥ a = 0) (hz : pencil H x v *ᵥ joined a b = 0) :
    a = 0 ∧ b = 0 := by
  have h := pencil_quadric hs hr hz
  have hAb : A ⬝ᵥ b = 0 := by
    simpa [ht, hw, eq_comm] using h A
  have hb : ∀ C : V, C ⬝ᵥ b = 0 := by
    intro C
    have hc := h (C + A)
    simp only [add_dotProduct, ha, hAb, ht, hw, add_zero] at hc
    linear_combination h C - hc
  have hp (C : V) : (C ⬝ᵥ w) * (C ⬝ᵥ a) = 0 := by
    rw [h, hb, mul_zero]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  let B : V := Pi.single i 1
  have hB : B ⬝ᵥ w ≠ 0 := by simpa [B, single_dotProduct] using hi
  have hBa := (mul_eq_zero.mp (hp B)).resolve_left hB
  have hCa (C : V) : C ⬝ᵥ a = 0 := by
    apply (mul_eq_zero.mp (show (B ⬝ᵥ w) * (C ⬝ᵥ a) = 0 from ?_)).resolve_left hB
    have hbc := hp (B + C)
    rw [add_dotProduct, add_dotProduct, hBa, zero_add] at hbc
    linear_combination hbc - hp C
  constructor
  · funext j
    simpa [single_dotProduct] using hCa (Pi.single j 1)
  · funext j
    simpa [single_dotProduct] using hb (Pi.single j 1)

lemma pencil_kernel (hs : Separates H) (hr : Equations H x v t w)
    (ht : A ⬝ᵥ t = 1) (hw : A ⬝ᵥ w = 0) (hn : w ≠ 0)
    {u : U} (ha : top A ⬝ᵥ u = 0) (hz : pencil H x v *ᵥ u = 0) : u = 0 := by
  rw [← joined_eta u] at ha hz ⊢
  rw [top_dot] at ha
  obtain ⟨ha', hb'⟩ := pencil_kernel_aux hs hr ht hw hn ha hz
  rw [ha', hb']
  funext k
  cases k <;> rfl

def rowMap (r : U) : U →ₗ[ℂ] ℂ where
  toFun := fun u => r ⬝ᵥ u
  map_add' := dotProduct_add r
  map_smul' := fun c u => dotProduct_smul c r u

/-- Choose nine linear combinations of the pencil rows, keeping the specified
normalizing row. This avoids making any choice of a particular nonzero minor. -/
lemma frame_of_injective (M : Matrix J D ℂ) (r : U) (hne : r ≠ 0)
    (hinj : ∀ u : U, r ⬝ᵥ u = 0 → M *ᵥ u = 0 → u = 0) :
    ∃ (e : D) (L : Frame), ((L * M).updateRow e r).det ≠ 0 := by
  let f := (rowMap r).prod M.toLin'
  have hf : LinearMap.ker f = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr (fun u hu => hinj u ?_ ?_)
    · exact congrArg Prod.fst hu
    · exact congrArg Prod.snd hu
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hf
  let L : Frame := LinearMap.toMatrix' (g.comp (LinearMap.inr ℂ ℂ W))
  have hL (u : U) (hu : r ⬝ᵥ u = 0) : (L * M) *ᵥ u = u := by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearMap.inr_apply]
    have hfu : f u = (0, M *ᵥ u) := Prod.ext hu rfl
    rw [← hfu, ← LinearMap.comp_apply, hg, LinearMap.id_apply]
  obtain ⟨e, he⟩ := Function.ne_iff.mp hne
  refine ⟨e, L, fun hd => ?_⟩
  obtain ⟨u, hu, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  rw [updateRow_mulVec] at hz
  have hru : r ⬝ᵥ u = 0 := by simpa using congrFun hz e
  rw [hL u hru] at hz
  have ho (k : D) (hk : k ≠ e) : u k = 0 := by
    simpa [Function.update_of_ne hk] using congrFun hz k
  have heq : r ⬝ᵥ u = r e * u e := by
    exact Finset.sum_eq_single e (fun k _ hk => by rw [ho k hk, mul_zero])
      (fun h => (h (Finset.mem_univ e)).elim)
  rw [heq] at hru
  apply hu
  funext k
  by_cases hk : k = e
  · subst k
    exact (mul_eq_zero.mp hru).resolve_left he
  · exact ho k hk

theorem formMatrix_nonzero (hs : Separates H) (hr : Equations H x v t w)
    (ht : A ⬝ᵥ t = 1) (hw : A ⬝ᵥ w = 0) (hn : w ≠ 0) :
    ∃ (e : D) (L : Frame), (formMatrix e L H x v A).det ≠ 0 := by
  have htop : top A ≠ 0 := by
    intro h
    have h' := (top_dot A t w).trans ht
    rw [h, zero_dotProduct] at h'
    exact zero_ne_one h'
  exact frame_of_injective (pencil H x v) (top A) htop
    (fun _ ha hz => pencil_kernel hs hr ht hw hn ha hz)

lemma formMatrix_change_row (hr : Equations H x v t w) (ht : A ⬝ᵥ t = 1)
    (e : D) (L : Frame) (B : V) :
    (formMatrix e L H x v B).det = (B ⬝ᵥ t) * (formMatrix e L H x v A).det := by
  let r := top B + (-(B ⬝ᵥ t)) • top A
  have hrw : r ⬝ᵥ joined t w = 0 := by
    unfold r
    rw [add_dotProduct, smul_dotProduct, top_dot, top_dot,
      ht, smul_eq_mul, mul_one, add_neg_cancel]
  have hn : joined t w ≠ 0 := by
    intro h
    have hh := (top_dot A t w).trans ht
    rw [h, dotProduct_zero] at hh
    exact zero_ne_one hh
  have hd : ((L * pencil H x v).updateRow e r).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨joined t w, hn, ?_⟩
    rw [updateRow_mulVec, ← mulVec_mulVec, pencil_annihilates hr, mulVec_zero, hrw]
    exact Function.update_eq_self e (0 : U)
  unfold r at hd
  rw [det_updateRow_add, det_updateRow_smul, neg_mul, ← sub_eq_add_neg] at hd
  exact sub_eq_zero.mp hd

def shear (c : ℂ) : Matrix D D ℂ :=
  fromBlocks 1 0 ((-12 * c) • (1 : Matrix I I ℂ)) 1

lemma shear_det (c : ℂ) : (shear c).det = 1 := by
  rw [shear, det_fromBlocks_zero₁₂, det_one, one_mul]

lemma shear_apply (a b : V) (c : ℂ) :
    (joined a b) ᵥ* shear c = joined (a + (-12 * c) • b) b := by
  simp only [shear, joined, vecMul_fromBlocks, Sum.elim_comp_inl, Sum.elim_comp_inr,
    vecMul_one, vecMul_zero, vecMul_smul, zero_add]

lemma pencil_shear (H : Arrangement) (x v : W) (c : ℂ) :
    pencil H x (v + c • x) = pencil H x v * shear c := by
  ext j k
  change _ = (joined ((12 * v j) • H j) ((-x j) • H j) ᵥ* shear c) k
  rw [shear_apply]
  simp only [pencil, Matrix.of_apply]
  cases k <;> simp only [joined, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

lemma formMatrix_shear (e : D) (L : Frame) (H : Arrangement) (x v : W) (A : V) (c : ℂ) :
    (formMatrix e L H x (v + c • x) A).det = (formMatrix e L H x v A).det := by
  have ht : top A ᵥ* shear c = top A := by
    rw [top, shear_apply, smul_zero, add_zero]
  have he : formMatrix e L H x (v + c • x) A = formMatrix e L H x v A * shear c := by
    rw [formMatrix, formMatrix, pencil_shear, updateRow_mul, ht, Matrix.mul_assoc]
  rw [he, det_mul, shear_det, mul_one]

lemma pencil_scale (H : Arrangement) (x v : W) (z : ℂ) :
    pencil H (z • x) (z • v) = z • pencil H x v := by
  ext j k
  cases k <;> simp only [pencil, Matrix.of_apply, joined, Sum.elim_inl, Sum.elim_inr,
    Pi.smul_apply, smul_eq_mul, Matrix.smul_apply] <;> ring

lemma formMatrix_scale (e : D) (L : Frame) (H : Arrangement) (x v : W) (A : V)
    {z : ℂ} (hz : z ≠ 0) :
    (formMatrix e L H (z • x) (z • v) A).det = z ^ 9 * (formMatrix e L H x v A).det := by
  apply mul_left_cancel₀ hz
  have he : (L * pencil H (z • x) (z • v)).updateRow e (z • top A) =
      z • formMatrix e L H x v A := by
    rw [pencil_scale, Matrix.mul_smul, formMatrix]
    ext i j
    by_cases h : i = e
    · subst i
      rw [updateRow_self, Matrix.smul_apply, updateRow_self, Pi.smul_apply]
    · rw [updateRow_ne h, Matrix.smul_apply, Matrix.smul_apply, updateRow_ne h]
  rw [formMatrix, ← det_updateRow_smul, he, det_smul]
  rw [show Fintype.card D = 10 by decide]
  ring

def value (e : D) (L : Frame) (H : Arrangement) (k : J) (x v : W) (A : V) : ℂ :=
  x k ^ 3 * (formMatrix e L H x v A).det

theorem value_invariant (e : D) (L : Frame) (k : J)
    (hr : Equations H x v t w) (ht : A ⬝ᵥ t = 1)
    {z : ℂ} (hz : z ≠ 0) (hB : z ^ 12 * (B ⬝ᵥ t) = 1) (c : ℂ) :
    value e L H k (z • x) (z • v + c • (z • x)) B = value e L H k x v A := by
  rw [value, value, formMatrix_shear, formMatrix_scale e L H x v B hz,
    formMatrix_change_row hr ht, Pi.smul_apply, smul_eq_mul]
  linear_combination x k ^ 3 * (formMatrix e L H x v A).det * hB

end Cotangent.Fermat

end

/-!
# Polynomial representatives of the quartic differentials

We check homogeneity one determinant term at a time. Every surviving term
uses exactly four linear entries from the first five columns and only
constants elsewhere. Holomorphic dependence on the chart point is checked
on each coefficient.
-/

noncomputable section

namespace Cotangent.Fermat

open Matrix MvPolynomial
open OMA.S_arxiv_2406_04139

abbrev E := Coordinates 2
abbrev P := MvPolynomial (Fin 2) ℂ
abbrev T := Matrix J (Fin 2) ℂ

def velocity (d : T) (j : J) : P :=
  ∑ i, C (d j i) * X i

def polyMatrix (e : D) (L : Frame) (H : Arrangement) (x : W) (d : T) (A : V) :
    Matrix D D P :=
  Matrix.of fun r => Sum.elim
    (fun i => if r = e then C (A i) else
      ∑ j, C (L r j) * (C 12 * velocity d j * C (H j i)))
    (fun i => if r = e then 0 else
      ∑ j, C (L r j) * (C (-x j) * C (H j i)))

def polynomial (e : D) (L : Frame) (H : Arrangement) (k : J)
    (x : W) (d : T) (A : V) : P :=
  C (x k ^ 3) * (polyMatrix e L H x d A).det

lemma velocity_eval (d : T) (u : E) (j : J) :
    eval u (velocity d j) = (d *ᵥ u) j := by
  simp [velocity, Matrix.mulVec, dotProduct]

lemma polyMatrix_eval (e : D) (L : Frame) (H : Arrangement) (x : W)
    (d : T) (A : V) (u : E) :
    (eval u).mapMatrix (polyMatrix e L H x d A) = formMatrix e L H x (d *ᵥ u) A := by
  ext i k
  by_cases hi : i = e
  · subst i
    cases k <;> simp [formMatrix, polyMatrix, top, joined]
  · cases k <;> simp [formMatrix, polyMatrix, hi, Matrix.mul_apply, pencil, joined, velocity_eval]

lemma polynomial_eval (e : D) (L : Frame) (H : Arrangement) (k : J)
    (x : W) (d : T) (A : V) (u : E) :
    eval u (polynomial e L H k x d A) = value e L H k x (d *ᵥ u) A := by
  rw [polynomial, map_mul, eval_C, RingHom.map_det, polyMatrix_eval]
  rfl

lemma mul_C_hom {q : P} {n : ℕ} (a : ℂ) (hq : q.IsHomogeneous n) :
    (C a * q).IsHomogeneous n := by
  simpa only [zero_add] using (isHomogeneous_C _ a).mul hq

lemma velocity_hom (d : T) (j : J) : (velocity d j).IsHomogeneous 1 := by
  exact IsHomogeneous.sum _ _ _ (fun i _ => mul_C_hom _ (isHomogeneous_X _ _))

variable (e : D) (L : Frame) (H : Arrangement) (x : W) (d : T) (A : V)

lemma left_hom {r : D} (hr : r ≠ e) (i : I) :
    (polyMatrix e L H x d A r (Sum.inl i)).IsHomogeneous 1 := by
  rw [polyMatrix, Matrix.of_apply, Sum.elim_inl, if_neg hr]
  apply IsHomogeneous.sum
  intro j _
  apply mul_C_hom
  exact (mul_C_hom _ (velocity_hom d j)).mul (isHomogeneous_C _ _)

lemma right_hom (r : D) (i : I) :
    (polyMatrix e L H x d A r (Sum.inr i)).IsHomogeneous 0 := by
  rw [polyMatrix, Matrix.of_apply, Sum.elim_inr]
  split
  · exact isHomogeneous_zero _ _ _
  · exact IsHomogeneous.sum _ _ _ (fun _ _ =>
      mul_C_hom _ (mul_C_hom _ (isHomogeneous_C _ _)))

lemma hom_prod_const {s : Finset I} {f : I → P} {n : ℕ}
    (h : ∀ i ∈ s, (f i).IsHomogeneous n) :
    (∏ i ∈ s, f i).IsHomogeneous (s.card * n) := by
  simpa only [Finset.sum_const, smul_eq_mul] using IsHomogeneous.prod s f (fun _ => n) h

lemma permutation_hom (σ : Equiv.Perm D) :
    (∏ i, polyMatrix e L H x d A (σ i) i).IsHomogeneous 4 := by
  cases hs : σ.symm e with
  | inr i =>
    have h : σ (Sum.inr i) = e := σ.eq_symm_apply.mp hs.symm
    rw [Finset.prod_eq_zero (Finset.mem_univ (Sum.inr i)) (by simp [polyMatrix, h])]
    exact isHomogeneous_zero _ _ _
  | inl i =>
    have h : σ (Sum.inl i) = e := σ.eq_symm_apply.mp hs.symm
    have hu : ∀ j ∈ Finset.univ.erase i, σ (Sum.inl j) ≠ e := by
      intro j hj he
      exact (Finset.mem_erase.mp hj).1 (Sum.inl.inj (σ.injective (he.trans h.symm)))
    have hh := hom_prod_const (f := fun j => polyMatrix e L H x d A (σ (Sum.inl j)) (Sum.inl j))
      (s := Finset.univ.erase i) (n := 1)
      (fun j hj => left_hom e L H x d A (hu j hj) j)
    have hl := hom_prod_const (f := fun j => polyMatrix e L H x d A (σ (Sum.inr j)) (Sum.inr j))
      (s := Finset.univ) (n := 0) (fun j _ => right_hom e L H x d A _ j)
    rw [Fintype.prod_sum_type, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), h]
    rw [show polyMatrix e L H x d A e (Sum.inl i) = C (A i) by simp [polyMatrix]]
    simpa [I] using (mul_C_hom (A i) hh).mul hl

lemma polynomial_hom (k : J) : (polynomial e L H k x d A).IsHomogeneous 4 := by
  apply mul_C_hom
  rw [Matrix.det_apply']
  apply IsHomogeneous.sum
  intro σ _
  simpa only [map_intCast] using
    mul_C_hom ((Equiv.Perm.sign σ : ℤ) : ℂ) (permutation_hom e L H x d A σ)

/-- Holomorphic dependence of each polynomial coefficient. -/
def Regular (S : Set E) (p : E → P) : Prop :=
  ∀ m : Fin 2 →₀ ℕ, DifferentiableOn ℂ (fun z => (p z).coeff m) S

variable {S : Set E} {p q : E → P}

lemma Regular.const (p : P) : Regular S (fun _ => p) :=
  fun _ => differentiableOn_const _

lemma Regular.constFamily {f : E → ℂ} (h : DifferentiableOn ℂ f S) :
    Regular S (fun z => C (f z)) := by
  intro m
  by_cases hm : 0 = m
  · simpa only [coeff_C, if_pos hm] using h
  · simp only [coeff_C, if_neg hm]
    exact differentiableOn_const _

lemma Regular.mul (hp : Regular S p) (hq : Regular S q) :
    Regular S (fun z => p z * q z) := by
  intro m
  simp only [coeff_mul]
  exact DifferentiableOn.fun_sum (fun i _ => (hp i.1).mul (hq i.2))

lemma Regular.sum {ι : Type} {s : Finset ι} {f : ι → E → P}
    (h : ∀ i ∈ s, Regular S (f i)) : Regular S (fun z => ∑ i ∈ s, f i z) := by
  intro m
  simp only [coeff_sum]
  exact DifferentiableOn.fun_sum (fun i hi => h i hi m)

lemma Regular.prod {ι : Type} {s : Finset ι} {f : ι → E → P}
    (h : ∀ i ∈ s, Regular S (f i)) : Regular S (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact Regular.const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma Regular.det {M : E → Matrix D D P}
    (h : ∀ i j, Regular S (fun z => M z i j)) : Regular S (fun z => (M z).det) := by
  simp only [Matrix.det_apply']
  exact Regular.sum (fun σ _ => (Regular.const _).mul (Regular.prod (fun i _ => h (σ i) i)))

variable {χ : E → W} {δ : E → T}
  (hx : ∀ j, DifferentiableOn ℂ (fun z => χ z j) S)
  (hd : ∀ j i, DifferentiableOn ℂ (fun z => δ z j i) S)

include hd in
lemma velocity_regular (j : J) : Regular S (fun z => velocity (δ z) j) := by
  exact Regular.sum (fun i _ => (Regular.constFamily (hd j i)).mul (Regular.const _))

include hx hd in
lemma entry_regular (r k : D) : Regular S (fun z => polyMatrix e L H (χ z) (δ z) A r k) := by
  by_cases h : r = e
  · subst r
    cases k <;> simp only [polyMatrix, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, if_true]
    · exact Regular.const _
    · exact Regular.const _
  cases k with
  | inl i =>
    simp only [polyMatrix, Matrix.of_apply, Sum.elim_inl, if_neg h]
    exact Regular.sum (fun j _ => (Regular.const _).mul
      (((Regular.const _).mul (velocity_regular hd j)).mul (Regular.const _)))
  | inr i =>
    simp only [polyMatrix, Matrix.of_apply, Sum.elim_inr, if_neg h]
    exact Regular.sum (fun j _ => (Regular.const _).mul
      ((Regular.constFamily (hx j).neg).mul (Regular.const _)))

include hx hd in
lemma polynomial_regular (k : J) :
    Regular S (fun z => polynomial e L H k (χ z) (δ z) A) := by
  have hc : DifferentiableOn ℂ (fun z => χ z k ^ 3) S := by
    simp only [pow_succ, pow_zero, one_mul]
    exact ((hx k).mul (hx k)).mul (hx k)
  exact (Regular.constFamily hc).mul
    (Regular.det (M := fun z => polyMatrix e L H (χ z) (δ z) A) (entry_regular e L H A hx hd))

end Cotangent.Fermat

end

/-!
# Descent to the chosen chart atlas

The structure below records the value and derivative of a normalized lift
of a surface to the diagonal cover. Its projection to projective four-space
is an immersion. No compactness or topology of the covering is used here.
-/

noncomputable section

namespace Cotangent.Fermat

open Matrix MvPolynomial
open OMA.S_arxiv_2406_04139

universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace E Y]
variable {H : Arrangement}

/-- Normalized homogeneous coordinates and their Jacobians in each chart. -/
structure Atlas (Y : Type u) [TopologicalSpace Y] [ChartedSpace E Y] (H : Arrangement) where
  idx : Y → J
  pos : Y → E → W
  jac : Y → E → T
  pos_diff : ∀ a j, DifferentiableOn ℂ (fun z => pos a z j) (chartAt E a).target
  jac_diff : ∀ a j i, DifferentiableOn ℂ (fun z => jac a z j i) (chartAt E a).target
  normalized : ∀ a z, z ∈ (chartAt E a).target → pos a z (idx a) = 1
  lift : ∀ a z, z ∈ (chartAt E a).target → ∀ u : E, ∃ t w : V,
    Equations H (pos a z) (jac a z *ᵥ u) t w ∧
    H (idx a) ⬝ᵥ w = 0 ∧ (u ≠ 0 → w ≠ 0)
  overlap : ∀ a b y, y ∈ (chartAt E a).source → y ∈ (chartAt E b).source →
    ∀ u : E, ∃ s c : ℂ, s ≠ 0 ∧ pos b (chartAt E b y) = s • pos a (chartAt E a y) ∧
      jac b (chartAt E b y) *ᵥ transitionDerivative (n := 2) a b y u =
        s • (jac a (chartAt E a y) *ᵥ u) + c • (s • pos a (chartAt E a y))

variable (F : Atlas Y H) (e : D) (L : Frame) (k : J)

def Atlas.quartic (a : Y) (z : E) : P :=
  polynomial e L H k (F.pos a z) (F.jac a z) (H (F.idx a))

lemma Atlas.quartic_symm : IsSymmetricDifferential 4 (F.quartic e L k) := by
  refine ⟨fun _ _ _ => polynomial_hom _ _ _ _ _ _ _, ?_, ?_⟩
  · intro a m
    exact polynomial_regular e L H (H (F.idx a)) (F.pos_diff a) (F.jac_diff a) k m
  intro a b y ha hb u
  obtain ⟨t, w, hr, _, _⟩ := F.lift a _ ((chartAt E a).map_source ha) u
  obtain ⟨s, c, hs, hp, hj⟩ := F.overlap a b y ha hb u
  have ht : H (F.idx a) ⬝ᵥ t = 1 := by
    rw [(hr _).1, F.normalized a _ ((chartAt E a).map_source ha), one_pow]
  have hB : s ^ 12 * (H (F.idx b) ⬝ᵥ t) = 1 := by
    have hh := F.normalized b _ ((chartAt E b).map_source hb)
    rw [hp, Pi.smul_apply, smul_eq_mul] at hh
    rw [(hr _).1, ← mul_pow, hh, one_pow]
  rw [Atlas.quartic, Atlas.quartic, polynomial_eval, polynomial_eval, hp, hj]
  exact (value_invariant e L k hr ht hs hB c).symm

include F

/-- A common degree of four suffices for all nonzero tangent vectors. -/
theorem Atlas.quartic_detects (hs : Separates H)
    (a : Y) (z : E) (hz : z ∈ (chartAt E a).target) (u : E) (hu : u ≠ 0) :
    ∃ R : Y → E → P, IsSymmetricDifferential 4 R ∧ eval u (R a z) ≠ 0 := by
  obtain ⟨t, w, hr, hw, hn⟩ := F.lift a z hz u
  have ht : H (F.idx a) ⬝ᵥ t = 1 := by
    rw [(hr _).1, F.normalized a _ hz, one_pow]
  obtain ⟨e, L, hm⟩ := formMatrix_nonzero hs hr ht hw (hn hu)
  refine ⟨_, F.quartic_symm e L (F.idx a), ?_⟩
  rw [Atlas.quartic, polynomial_eval, value, F.normalized a z hz, one_pow, one_mul]
  exact hm

theorem Atlas.weak (hs : Separates H) : HasWeaklySemiampleCotangent Y 2 :=
  ⟨4, by decide, F.quartic_detects hs⟩

end Cotangent.Fermat

end

/-!
# Obtaining the descent data from analytic lifts

This file takes normalized homogeneous coordinates x and t in the chosen
charts. We derive the required tangent equations and transition rules by
differentiation, including the derivative of the projective scale.
-/

noncomputable section

namespace Cotangent.Fermat

open Matrix Filter
open OMA.S_arxiv_2406_04139
open scoped Manifold ContDiff Topology

universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace E Y]
variable {H : Arrangement}

def jacobian (f : E → W) (z : E) : T :=
  LinearMap.toMatrix' (fderiv ℂ f z).toLinearMap

lemma jacobian_apply (f : E → W) (z u : E) :
    jacobian f z *ᵥ u = fderiv ℂ f z u := by
  rw [jacobian, LinearMap.toMatrix'_mulVec]
  rfl

lemma jacobian_diff {f : E → W} {S : Set E} (h : AnalyticOnNhd ℂ f S)
    (j : J) (i : Fin 2) : DifferentiableOn ℂ (fun z => jacobian f z j i) S := by
  simp only [jacobian, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
  exact differentiableOn_pi.mp
    (h.fderiv.differentiableOn.clm_apply (differentiableOn_const (Pi.single i 1))) j

variable {f : E → W} {g : E → V} {z : E}

lemma apply_deriv {F : E → W} (h : DifferentiableAt ℂ F z) (j : J) :
    HasFDerivAt (fun y => F y j) ((ContinuousLinearMap.proj j).comp (fderiv ℂ F z)) z := by
  exact (ContinuousLinearMap.proj j).hasFDerivAt.comp z h.hasFDerivAt

lemma equation_deriv (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z)
    (hr : ∀ᶠ y in 𝓝 z, ∀ j, H j ⬝ᵥ g y = f y j ^ 12) (u : E) :
    Equations H (f z) (jacobian f z *ᵥ u) (g z) (fderiv ℂ g z u) := by
  intro j
  refine ⟨hr.self_of_nhds j, ?_⟩
  let L : V →L[ℂ] ℂ := ∑ i, H j i • ContinuousLinearMap.proj i
  have hL (a : V) : L a = H j ⬝ᵥ a := by
    simp [L, dotProduct]
  have hl := L.hasFDerivAt.comp z hg.hasFDerivAt
  have hp := (apply_deriv hf j).pow 12
  have hfun : (L ∘ g) =ᶠ[𝓝 z] (fun y => f y j ^ 12) := by
    filter_upwards [hr] with y hy
    exact (hL _).trans (hy _)
  have he := hl.unique (hp.congr_of_eventuallyEq hfun)
  rw [jacobian_apply, ← hL]
  have hu := DFunLike.congr_fun he u
  simpa [nsmul_eq_mul] using hu

lemma normalized_deriv (hf : DifferentiableAt ℂ f z) (j : J)
    (hn : ∀ᶠ y in 𝓝 z, f y j = 1) (u : E) :
    (jacobian f z *ᵥ u) j = 0 := by
  rw [jacobian_apply]
  have hc : HasFDerivAt (fun y => f y j) (0 : E →L[ℂ] ℂ) z :=
    (hasFDerivAt_const (1 : ℂ) z).congr_of_eventuallyEq hn
  exact DFunLike.congr_fun ((apply_deriv hf j).unique hc) u

/-- Differentiate a projective identification of two lifts. Normalizing one
coordinate makes the scalar function a component of the second lift. -/
lemma scale_deriv {f g : E → W} {ψ : E → E} {ψ' : E →L[ℂ] E} (j : J)
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g (ψ z))
    (hψ : HasFDerivAt ψ ψ' z) (hn : ∀ᶠ y in 𝓝 z, f y j = 1)
    (he : ∀ᶠ y in 𝓝 z, ∃ s : ℂ, s ≠ 0 ∧ g (ψ y) = s • f y) (u : E) :
    ∃ s c : ℂ, s ≠ 0 ∧ g (ψ z) = s • f z ∧
      jacobian g (ψ z) *ᵥ ψ' u = s • (jacobian f z *ᵥ u) + c • (s • f z) := by
  let r := fun y => g (ψ y) j
  have hr : ∀ᶠ y in 𝓝 z, r y ≠ 0 ∧ g (ψ y) = r y • f y := by
    filter_upwards [hn, he] with y hn' he'
    obtain ⟨s, hs, hs'⟩ := he'
    have hh : r y = s := by
      unfold r
      rw [hs', Pi.smul_apply, hn', smul_eq_mul, mul_one]
    rw [hh]
    exact ⟨hs, hs'⟩
  have hh : (g ∘ ψ) =ᶠ[𝓝 z] r • f := hr.mono (fun _ hy => hy.2)
  have hdr : DifferentiableAt ℂ r z :=
    ((apply_deriv hg j).comp z hψ).differentiableAt
  have hl := hg.hasFDerivAt.comp z hψ
  have hq := (hdr.hasFDerivAt.smul hf.hasFDerivAt).congr_of_eventuallyEq hh
  have hnz := hr.self_of_nhds.1
  refine ⟨r z, fderiv ℂ r z u / r z, hnz, hr.self_of_nhds.2, ?_⟩
  rw [jacobian_apply, jacobian_apply, smul_smul, div_mul_cancel₀ _ hnz]
  exact DFunLike.congr_fun (hl.unique hq) u

/-- Local normalized lifts of an immersed surface to the diagonal cover. -/
structure Lifts (Y : Type u) [TopologicalSpace Y] [ChartedSpace E Y] (H : Arrangement) where
  idx : Y → J
  pos : Y → E → W
  base : Y → E → V
  analytic : ∀ a, AnalyticOnNhd ℂ (pos a) (chartAt E a).target
  diff : ∀ a, DifferentiableOn ℂ (base a) (chartAt E a).target
  normalized : ∀ a z, z ∈ (chartAt E a).target → pos a z (idx a) = 1
  equation : ∀ a z, z ∈ (chartAt E a).target → ∀ j, H j ⬝ᵥ base a z = pos a z j ^ 12
  immersion : ∀ a z, z ∈ (chartAt E a).target → Function.Injective (fderiv ℂ (base a) z)
  projective : ∀ a b y, y ∈ (chartAt E a).source → y ∈ (chartAt E b).source →
    ∃ s : ℂ, s ≠ 0 ∧ pos b (chartAt E b y) = s • pos a (chartAt E a y)

variable (F : Lifts Y H)

lemma Lifts.tangent (a : Y) (z : E) (hz : z ∈ (chartAt E a).target) (u : E) :
    ∃ t w : V, Equations H (F.pos a z) (jacobian (F.pos a) z *ᵥ u) t w ∧
      H (F.idx a) ⬝ᵥ w = 0 ∧ (u ≠ 0 → w ≠ 0) := by
  have hs := (chartAt E a).open_target.mem_nhds hz
  have hf := (F.analytic a z hz).differentiableAt
  have hg := (F.diff a).differentiableAt hs
  have he : ∀ᶠ y in 𝓝 z, ∀ j, H j ⬝ᵥ F.base a y = F.pos a y j ^ 12 := by
    filter_upwards [hs] with y hy using F.equation a y hy
  have hn : ∀ᶠ y in 𝓝 z, F.pos a y (F.idx a) = 1 := by
    filter_upwards [hs] with y hy using F.normalized a y hy
  have hr := equation_deriv hf hg he u
  refine ⟨_, _, hr, ?_, ?_⟩
  · rw [(hr _).2, normalized_deriv hf _ hn, mul_zero]
  · intro hu hw
    exact hu (F.immersion a z hz (hw.trans (map_zero _).symm))

lemma Lifts.nearby {a b y : Y} (ha : y ∈ (chartAt E a).source)
    (hb : y ∈ (chartAt E b).source) :
    ∀ᶠ z in 𝓝 (chartAt E a y), ∃ s : ℂ, s ≠ 0 ∧
      F.pos b (chartAt E b ((chartAt E a).symm z)) = s • F.pos a z := by
  have ht := (chartAt E a).map_source ha
  have hu : ∀ᶠ z in 𝓝 (chartAt E a y), (chartAt E a).symm z ∈ (chartAt E b).source := by
    apply ((chartAt E a).continuousAt_symm ht).preimage_mem_nhds
    rw [(chartAt E a).left_inv ha]
    exact (chartAt E b).open_source.mem_nhds hb
  filter_upwards [(chartAt E a).open_target.mem_nhds ht, hu] with z hz hz'
  have he := F.projective a b _ ((chartAt E a).map_target hz) hz'
  rwa [(chartAt E a).right_inv hz] at he

variable [IsManifold (ComplexModel 2) ω Y]

private lemma transition_deriv {a b y : Y} (ha : y ∈ (chartAt E a).source)
    (hb : y ∈ (chartAt E b).source) :
    HasFDerivAt (fun z => chartAt E b ((chartAt E a).symm z))
      (transitionDerivative (n := 2) a b y) (chartAt E a y) := by
  let M := ComplexModel 2
  have ht : extChartAt M a y ∈ ((extChartAt M a).symm ≫ extChartAt M b).source := by
    have hu : y ∈ (extChartAt M a).source := by simpa only [extChartAt_source] using ha
    refine ⟨(extChartAt M a).map_source hu, ?_⟩
    change (extChartAt M a).symm (extChartAt M a y) ∈ (extChartAt M b).source
    rw [(extChartAt M a).left_inv hu]
    simpa only [extChartAt_source] using hb
  have h := contDiffWithinAt_ext_coord_change (I := M) (n := ω) b a ht
  have hu : Set.range ⇑M = Set.univ := Set.range_id
  rw [hu, contDiffWithinAt_univ] at h
  exact (h.differentiableAt (by simp)).hasFDerivAt

def Lifts.atlas : Atlas Y H where
  idx := F.idx
  pos := F.pos
  jac := fun a => jacobian (F.pos a)
  pos_diff := fun a => differentiableOn_pi.mp (F.analytic a).differentiableOn
  jac_diff := fun a => jacobian_diff (F.analytic a)
  normalized := F.normalized
  lift := F.tangent
  overlap := by
    intro a b y ha hb u
    have ht := (chartAt E a).map_source ha
    have hf := (F.analytic a _ ht).differentiableAt
    have hg : DifferentiableAt ℂ (F.pos b) (chartAt E b ((chartAt E a).symm (chartAt E a y))) := by
      rw [(chartAt E a).left_inv ha]
      exact (F.analytic b _ ((chartAt E b).map_source hb)).differentiableAt
    have hn : ∀ᶠ z in 𝓝 (chartAt E a y), F.pos a z (F.idx a) = 1 := by
      filter_upwards [(chartAt E a).open_target.mem_nhds ht] with z hz using F.normalized a z hz
    have h := scale_deriv (F.idx a) hf hg (transition_deriv ha hb) hn (F.nearby ha hb) u
    rwa [(chartAt E a).left_inv ha] at h

include F in
theorem Lifts.weak (hs : Separates H) : HasWeaklySemiampleCotangent Y 2 :=
  F.atlas.weak hs

end Cotangent.Fermat

end

/-!
# An explicit arrangement separating quadrics

Use the five positive integers 1, 2, 3, 5, 7. Their fifteen unordered
products are distinct. At the j-th row the entries are their j-th powers.
Vandermonde interpolation then writes any quadratic evaluation as a linear
combination of the evaluations at the first fifteen rows.
-/

noncomputable section

namespace Cotangent.Fermat

open Matrix
open OMA.S_arxiv_2406_04139
open scoped ContDiff

def bases : I → ℕ := ![1, 2, 3, 5, 7]

def explicit : Arrangement := Matrix.of fun j i => (bases i : ℂ) ^ (j : ℕ)

def pairs : Fin 15 → I × I :=
  ![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 2), (1, 3),
    (1, 4), (2, 2), (2, 3), (2, 4), (3, 3), (3, 4), (4, 4)]

def node (k : Fin 15) : ℕ := bases (pairs k).1 * bases (pairs k).2

lemma pairs_cover : ∀ i j : I, ∃ k, pairs k = (i,j) ∨ pairs k = (j,i) := by
  decide

lemma nodes_distinct : Function.Injective node := by
  unfold Function.Injective
  decide

lemma vandermonde_surjective :
    Function.Surjective (vandermonde (fun k => (node k : ℂ))).mulVec := by
  rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    Matrix.det_vandermonde_ne_zero_iff]
  exact fun _ _ h => nodes_distinct (Nat.cast_injective h)

def rowIndex (k : Fin 15) : J := k.castLE (by decide)

lemma interpolates (A : V) :
    ∃ c : Fin 15 → ℂ, ∀ i j : I,
      A i * A j = ∑ n, c n * (explicit (rowIndex n) i * explicit (rowIndex n) j) := by
  obtain ⟨c, hc⟩ := vandermonde_surjective (fun k => A (pairs k).1 * A (pairs k).2)
  have he (k : Fin 15) : A (pairs k).1 * A (pairs k).2 =
      ∑ n, c n * (explicit (rowIndex n) (pairs k).1 * explicit (rowIndex n) (pairs k).2) := by
    refine (congrFun hc k).symm.trans ?_
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro n _
    rw [Matrix.vandermonde_apply, node, Nat.cast_mul, mul_pow, mul_comm]
    rfl
  refine ⟨c, fun i j => ?_⟩
  obtain ⟨k, hk | hk⟩ := pairs_cover i j
  · simpa only [hk] using he k
  · simpa only [hk, mul_comm (A j) (A i),
      mul_comm (explicit _ j) (explicit _ i)] using he k

lemma quadric_expand (A a b : V) :
    (A ⬝ᵥ a) * (A ⬝ᵥ b) = ∑ i, ∑ j, (A i * A j) * (a i * b j) := by
  rw [dotProduct, dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma interpolates_product (A : V) (c : Fin 15 → ℂ)
    (hc : ∀ i j : I, A i * A j =
      ∑ n, c n * (explicit (rowIndex n) i * explicit (rowIndex n) j)) (a b : V) :
    (A ⬝ᵥ a) * (A ⬝ᵥ b) = ∑ n, c n *
      ((explicit (rowIndex n) ⬝ᵥ a) * (explicit (rowIndex n) ⬝ᵥ b)) := by
  rw [quadric_expand]
  simp_rw [hc, Finset.sum_mul]
  simp_rw [quadric_expand, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_assoc _ _ _

theorem explicit_separates : Separates explicit := by
  intro w a t b h A
  obtain ⟨c, hc⟩ := interpolates A
  rw [interpolates_product A c hc, interpolates_product A c hc]
  exact Finset.sum_congr rfl (fun n _ => congrArg (c n * ·) (h _))

/-- The diagonal cover defined by this numerical arrangement needs no
further assumption on the quadrics in its tangent-separation theorem. -/
theorem weak_of_explicit {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold (ComplexModel 2) ω Y] (F : Lifts Y explicit) :
    HasWeaklySemiampleCotangent Y 2 :=
  F.weak explicit_separates

end Cotangent.Fermat

end

/-!
# General position on the initial plane

Eliminate coordinates 0 and 1 using the two equations cutting out the
plane. This leaves integer rows with three coordinates. All determinants
are checked in the kernel.
-/

noncomputable section

namespace Cotangent.Fermat

open Matrix

abbrev A16 := Fin 16
abbrev Plane := Fin 3 → ℂ

def delta (d : ℤ) (j : ℕ) : ℤ := d ^ j - d ^ 16

def sumDelta (d : ℤ) : ℤ := delta d 0 + delta d 1 + delta d 2 + delta d 3

def reduced (j : A16) (d : ℤ) : ℤ :=
  sumDelta 2 * delta d j - sumDelta d * delta 2 j

def area (i j k : A16) : ℤ :=
  reduced i 3 * (reduced j 5 * reduced k 7 - reduced j 7 * reduced k 5)
    - reduced i 5 * (reduced j 3 * reduced k 7 - reduced j 7 * reduced k 3)
    + reduced i 7 * (reduced j 3 * reduced k 5 - reduced j 5 * reduced k 3)

lemma area_ne_ordered :
    ∀ i j k : A16, i < j → j < k → area i j k ≠ 0 := by
  decide +kernel

lemma area_swap₁₂ (i j k : A16) : area i j k = -area j i k := by
  unfold area
  ring

lemma area_swap₂₃ (i j k : A16) : area i j k = -area i k j := by
  unfold area
  ring

lemma area_ne (i j k : A16) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    area i j k ≠ 0 := by
  rcases lt_or_gt_of_ne hij with h₁ | h₁
  · rcases lt_or_gt_of_ne hjk with h₂ | h₂
    · exact area_ne_ordered i j k h₁ h₂
    · rw [area_swap₂₃, neg_ne_zero]
      rcases lt_or_gt_of_ne hik with h₃ | h₃
      · exact area_ne_ordered i k j h₃ h₂
      · rw [area_swap₁₂, neg_ne_zero]
        exact area_ne_ordered k i j h₃ h₁
  · rw [area_swap₁₂, neg_ne_zero]
    rcases lt_or_gt_of_ne hik with h₂ | h₂
    · exact area_ne_ordered j i k h₁ h₂
    · rw [area_swap₂₃, neg_ne_zero]
      rcases lt_or_gt_of_ne hjk with h₃ | h₃
      · exact area_ne_ordered j k i h₃ h₂
      · rw [area_swap₁₂, neg_ne_zero]
        exact area_ne_ordered k j i h₃ h₁

variable (K : Type*) [Field K]

def planeRow (i : A16) : Fin 3 → K :=
  ![(reduced i 3 : K), (reduced i 5 : K), (reduced i 7 : K)]

def planeMatrix (i j k : A16) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![planeRow K i, planeRow K j, planeRow K k]

lemma plane_det (i j k : A16) :
    (planeMatrix K i j k).det = (area i j k : K) := by
  rw [Matrix.det_fin_three]
  simp [planeMatrix, planeRow, area]
  ring

lemma plane_apply (i j k : A16) (t : Fin 3 → K) :
    planeMatrix K i j k *ᵥ t = ![planeRow K i ⬝ᵥ t, planeRow K j ⬝ᵥ t, planeRow K k ⬝ᵥ t] := by
  funext r
  fin_cases r <;> rfl

variable [CharZero K]

lemma plane_unit (i j k : A16) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    IsUnit (planeMatrix K i j k) := by
  rw [Matrix.isUnit_iff_isUnit_det, plane_det, isUnit_iff_ne_zero]
  exact Int.cast_ne_zero.mpr (area_ne i j k hij hik hjk)

theorem plane_surjective (i j k : A16) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Function.Surjective (fun t : Fin 3 → K =>
      ![planeRow K i ⬝ᵥ t, planeRow K j ⬝ᵥ t, planeRow K k ⬝ᵥ t]) := by
  intro u
  obtain ⟨t, ht⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (plane_unit K i j k hij hik hjk) u
  exact ⟨t, (plane_apply K i j k t).symm.trans ht⟩

theorem plane_injective (i j k : A16) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Function.Injective (fun t : Fin 3 → K =>
      ![planeRow K i ⬝ᵥ t, planeRow K j ⬝ᵥ t, planeRow K k ⬝ᵥ t]) := by
  intro t u he
  apply Matrix.mulVec_injective_iff_isUnit.mpr (plane_unit K i j k hij hik hjk)
  rw [plane_apply, plane_apply]
  exact he

lemma planeRow_complex (i : A16) (j : Fin 3) : (planeRow ℝ i j : ℂ) = planeRow ℂ i j := by
  fin_cases j <;> simp [planeRow]

end Cotangent.Fermat

end

/-!
# Explicit linear coordinates on the base plane

The initial surface projects to the plane cut out by row 16 and by
the sum of rows 0 through 3. On this plane the three final coordinates
are free, and the remaining linear forms reduce to the integer rows
already checked for general position.
-/

noncomputable section

namespace Cotangent.Fermat

open Matrix

def row (j : J) (t : V) : ℂ := explicit j ⬝ᵥ t

def ell (t : V) : ℂ := row 0 t + row 1 t + row 2 t + row 3 t

def lastThree (t : V) : Plane := ![t 2, t 3, t 4]

def scale : ℂ := (sumDelta 2 : ℂ)

lemma scale_ne : scale ≠ 0 := by
  apply Int.cast_ne_zero.mpr
  decide

lemma row_formula (j : J) (t : V) :
    row j t = t 0 + (2 : ℂ) ^ (j : ℕ) * t 1 + (3 : ℂ) ^ (j : ℕ) * t 2 +
      (5 : ℂ) ^ (j : ℕ) * t 3 + (7 : ℂ) ^ (j : ℕ) * t 4 := by
  simp [row, explicit, bases, dotProduct, Fin.sum_univ_five, I]

lemma row_sub (j : A16) (t : V) :
    row j.castSucc t - row 16 t =
      (delta 2 j : ℂ) * t 1 + (delta 3 j : ℂ) * t 2 +
      (delta 5 j : ℂ) * t 3 + (delta 7 j : ℂ) * t 4 := by
  rw [row_formula, row_formula]
  simp [delta]
  ring

lemma ell_sub (t : V) :
    ell t - 4 * row 16 t = scale * t 1 + (sumDelta 3 : ℂ) * t 2 +
      (sumDelta 5 : ℂ) * t 3 + (sumDelta 7 : ℂ) * t 4 := by
  have he : ell t - 4 * row 16 t =
      (row (0 : A16).castSucc t - row 16 t) + (row (1 : A16).castSucc t - row 16 t) +
      (row (2 : A16).castSucc t - row 16 t) + (row (3 : A16).castSucc t - row 16 t) := by
    change ell t - 4 * row 16 t = (row 0 t - row 16 t) + (row 1 t - row 16 t) +
      (row 2 t - row 16 t) + (row 3 t - row 16 t)
    unfold ell
    ring
  rw [he]
  simp only [row_sub, scale, sumDelta, Int.cast_add, show ((0 : A16) : ℕ) = 0 by rfl,
    show ((1 : A16) : ℕ) = 1 by rfl, show ((2 : A16) : ℕ) = 2 by rfl,
    show ((3 : A16) : ℕ) = 3 by rfl]
  ring

lemma plane_identity (j : A16) (t : V) :
    planeRow ℂ j ⬝ᵥ lastThree t =
      scale * (row j.castSucc t - row 16 t) - (delta 2 j : ℂ) * (ell t - 4 * row 16 t) := by
  rw [row_sub, ell_sub]
  rw [dotProduct, Fin.sum_univ_three]
  change (reduced j 3 : ℂ) * t 2 + (reduced j 5 : ℂ) * t 3 + (reduced j 7 : ℂ) * t 4 = _
  simp only [reduced, scale, Int.cast_mul, Int.cast_sub]
  ring

lemma on_plane {t : V} (h₁ : row 16 t = 0) (h₂ : ell t = 0) (j : A16) :
    planeRow ℂ j ⬝ᵥ lastThree t = scale * row j.castSucc t := by
  rw [plane_identity, h₁, h₂]
  ring

/-- The two eliminated coordinates can also be recovered for prescribed
values of row 16 and of the row sum. -/
def liftedOne (r s : ℂ) (u : Plane) : ℂ :=
  (s - 4 * r - (sumDelta 3 : ℂ) * u 0 - (sumDelta 5 : ℂ) * u 1 - (sumDelta 7 : ℂ) * u 2) / scale

def lifted (r s : ℂ) (u : Plane) : V :=
  ![r - 2 ^ 16 * liftedOne r s u - 3 ^ 16 * u 0 - 5 ^ 16 * u 1 - 7 ^ 16 * u 2,
    liftedOne r s u, u 0, u 1, u 2]

lemma lastThree_lifted (r s : ℂ) (u : Plane) : lastThree (lifted r s u) = u := by
  funext k
  fin_cases k <;> rfl

lemma row_lifted (r s : ℂ) (u : Plane) : row 16 (lifted r s u) = r := by
  rw [row_formula]
  change r - 2 ^ 16 * liftedOne r s u - 3 ^ 16 * u 0 - 5 ^ 16 * u 1 - 7 ^ 16 * u 2 +
    2 ^ 16 * liftedOne r s u + 3 ^ 16 * u 0 + 5 ^ 16 * u 1 + 7 ^ 16 * u 2 = r
  ring

lemma ell_lifted (r s : ℂ) (u : Plane) : ell (lifted r s u) = s := by
  have he := ell_sub (lifted r s u)
  rw [row_lifted] at he
  have hc : scale * liftedOne r s u =
      s - 4 * r - (sumDelta 3 : ℂ) * u 0 - (sumDelta 5 : ℂ) * u 1 - (sumDelta 7 : ℂ) * u 2 :=
    mul_div_cancel₀ _ scale_ne
  change ell (lifted r s u) - 4 * r = scale * liftedOne r s u +
    (sumDelta 3 : ℂ) * u 0 + (sumDelta 5 : ℂ) * u 1 + (sumDelta 7 : ℂ) * u 2 at he
  rw [hc] at he
  linear_combination he

lemma lifted_lastThree (t : V) : lifted (row 16 t) (ell t) (lastThree t) = t := by
  have he : liftedOne (row 16 t) (ell t) (lastThree t) = t 1 := by
    unfold liftedOne
    apply (div_eq_iff scale_ne).mpr
    change ell t - 4 * row 16 t - (sumDelta 3 : ℂ) * t 2 -
      (sumDelta 5 : ℂ) * t 3 - (sumDelta 7 : ℂ) * t 4 = t 1 * scale
    rw [ell_sub]
    ring
  unfold lifted
  rw [he]
  funext k
  fin_cases k
  · change row 16 t - 2 ^ 16 * t 1 - 3 ^ 16 * t 2 - 5 ^ 16 * t 3 - 7 ^ 16 * t 4 = t 0
    rw [row_formula, show ((16 : J) : ℕ) = 16 by rfl]
    ring
  all_goals rfl

def demanded (i : A16) (r s y : ℂ) := scale * (y - r) - (delta 2 i : ℂ) * (s - 4 * r)

lemma demand_iff (i : A16) (r s y : ℂ) (u : Plane) :
    planeRow ℂ i ⬝ᵥ u = demanded i r s y ↔ row i.castSucc (lifted r s u) = y := by
  have he := plane_identity i (lifted r s u)
  rw [lastThree_lifted, row_lifted, ell_lifted] at he
  rw [he, demanded, sub_left_inj, mul_right_inj' scale_ne, sub_left_inj]

theorem five_surjective (i j k : A16) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (r s a b c : ℂ) : ∃ t : V, row 16 t = r ∧ ell t = s ∧
      row i.castSucc t = a ∧ row j.castSucc t = b ∧ row k.castSucc t = c := by
  obtain ⟨u, hu⟩ := plane_surjective ℂ i j k hij hik hjk
    ![demanded i r s a, demanded j r s b, demanded k r s c]
  refine ⟨lifted r s u, row_lifted _ _ _, ell_lifted _ _ _,
    (demand_iff _ _ _ _ _).mp ?_, (demand_iff _ _ _ _ _).mp ?_, (demand_iff _ _ _ _ _).mp ?_⟩
  · exact congrFun hu 0
  · exact congrFun hu 1
  · exact congrFun hu 2

theorem five_injective (i j k : A16) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {t w : V} (hr : row 16 t = row 16 w) (hs : ell t = ell w)
    (ha : row i.castSucc t = row i.castSucc w) (hb : row j.castSucc t = row j.castSucc w)
    (hc : row k.castSucc t = row k.castSucc w) : t = w := by
  have he : lastThree t = lastThree w := by
    apply plane_injective ℂ i j k hij hik hjk
    simp only [plane_identity, hr, hs, ha, hb, hc]
  calc
    t = lifted (row 16 t) (ell t) (lastThree t) := (lifted_lastThree _).symm
    _ = lifted (row 16 w) (ell w) (lastThree w) := by rw [he, hr, hs]
    _ = w := lifted_lastThree _

theorem five_zero (i j k : A16) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {t : V} (hr : row 16 t = 0) (hs : ell t = 0)
    (ha : row i.castSucc t = 0) (hb : row j.castSucc t = 0)
    (hc : row k.castSucc t = 0) : t = 0 := by
  apply five_injective i j k hij hik hjk
  · simpa [row] using hr
  · simpa [ell, row] using hs
  · simpa [row] using ha
  · simpa [row] using hb
  · simpa [row] using hc

end Cotangent.Fermat

end

/-!
# Signs on the real parameter rectangle

Cramer's rule with rows 0, 1, 2 of the reduced plane gives a single
affine expression for each remaining coordinate. The exact integer
inequalities suffice on the whole closed rectangle.
-/

noncomputable section

namespace Cotangent.Fermat

open Matrix Set

lemma area012_neg : area 0 1 2 < 0 := by decide +kernel

lemma rectangle_signs : ∀ j : A16, 4 ≤ j.val →
    0 < area j 1 2 ∧ 0 < area 0 1 j ∧
    area 0 j 2 < area j 1 2 ∧ area 0 j 2 < area 0 1 j := by
  decide +kernel

def tripleDet (p q r : Plane) := (Matrix.of ![p,q,r]).det

lemma triple_relation (a b c d t : Plane) :
    tripleDet a b c * (d ⬝ᵥ t) =
      tripleDet d b c * (a ⬝ᵥ t) + tripleDet a d c * (b ⬝ᵥ t) +
      tripleDet a b d * (c ⬝ᵥ t) := by
  simp [tripleDet, det_fin_three, dotProduct, Fin.sum_univ_three]
  ring

lemma row_relation (j : A16) (v : V) (hr : row 16 v = 0) (hs : ell v = 0) :
    (area 0 1 2 : ℂ) * row j.castSucc v =
      (area j 1 2 : ℂ) * row 0 v + (area 0 j 2 : ℂ) * row 1 v +
      (area 0 1 j : ℂ) * row 2 v := by
  have he := triple_relation (planeRow ℂ 0) (planeRow ℂ 1)
    (planeRow ℂ 2) (planeRow ℂ j) (lastThree v)
  have hd (i j k : A16) :
      tripleDet (planeRow ℂ i) (planeRow ℂ j) (planeRow ℂ k) = (area i j k : ℂ) :=
    plane_det ℂ _ _ _
  simp only [hd, on_plane hr hs] at he
  rw [show (0 : A16).castSucc = (0 : J) by rfl,
    show (1 : A16).castSucc = (1 : J) by rfl,
    show (2 : A16).castSucc = (2 : J) by rfl] at he
  apply mul_left_cancel₀ scale_ne
  linear_combination he

def rectangleValue (j : A16) (t u : ℝ) : ℝ :=
  ((area j 1 2 : ℝ) * t - (area 0 j 2 : ℝ) * u + (area 0 1 j : ℝ) * (1 - t)) /
    (area 0 1 2 : ℝ)

private lemma corner_bound (a b u : ℝ) (ha : 0 < a) (hab : b < a)
    (hu : u ∈ Icc (0 : ℝ) 1) : b * u < a := by
  rcases le_total 0 b with h | h
  · exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hu.2 h) hab
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg h hu.1) ha

theorem rectangleValue_negative (j : A16) (hj : 4 ≤ j.val) (t u : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    rectangleValue j t u < 0 := by
  obtain ⟨ha, hc, hba, hbc⟩ := rectangle_signs j hj
  apply div_neg_of_pos_of_neg _ (show (area 0 1 2 : ℝ) < 0 by exact_mod_cast area012_neg)
  have he := corner_bound (area j 1 2) (area 0 j 2) u
    (by exact_mod_cast ha) (by exact_mod_cast hba) hu
  have hf := corner_bound (area 0 1 j) (area 0 j 2) u
    (by exact_mod_cast hc) (by exact_mod_cast hbc) hu
  rcases le_total (area j 1 2 : ℝ) (area 0 1 j : ℝ) with h | h
  · linarith only [he, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ht.2)]
  · linarith only [hf, mul_nonneg (sub_nonneg.mpr h) ht.1]

theorem rectangle_formula (j : A16) (v : V) (hr : row 16 v = 0) (hs : ell v = 0)
    (t u : ℝ) (h0 : row 0 v = (t : ℂ)) (h1 : row 1 v = -(u : ℂ))
    (h2 : row 2 v = 1 - (t : ℂ)) : row j.castSucc v = (rectangleValue j t u : ℂ) := by
  have hn : (area 0 1 2 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr area012_neg.ne
  unfold rectangleValue
  push_cast
  rw [eq_div_iff hn, mul_comm, row_relation j v hr hs, h0, h1, h2]
  ring

theorem rectangle_negative (j : A16) (hj : 4 ≤ j.val) (v : V) (hr : row 16 v = 0)
    (hs : ell v = 0) (t u : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (h0 : row 0 v = (t : ℂ)) (h1 : row 1 v = -(u : ℂ))
    (h2 : row 2 v = 1 - (t : ℂ)) :
    (row j.castSucc v).re < 0 ∧ (row j.castSucc v).im = 0 := by
  rw [rectangle_formula j v hr hs t u h0 h1 h2]
  exact ⟨rectangleValue_negative j hj t u ht hu, rfl⟩

lemma rectangle_exists (t u : ℂ) :
    ∃ v, row 16 v = 0 ∧ ell v = 0 ∧ row 0 v = t ∧ row 1 v = -u ∧
      row 2 v = 1 - t ∧ row 3 v = u - 1 := by
  obtain ⟨v, hr, hs, h0, h1, h2⟩ := five_surjective 0 1 2
    (by decide) (by decide) (by decide) 0 0 t (-u) (1 - t)
  refine ⟨v, hr, hs, h0, h1, h2, ?_⟩
  change row 0 v = t at h0
  change row 1 v = -u at h1
  change row 2 v = 1 - t at h2
  rw [ell, h0, h1, h2] at hs
  linear_combination hs

end Cotangent.Fermat

end

/-!
# The two moving equations and their derivatives

The first equation is linear. The other is a sum of twelfth powers of
four linear forms. At parameter zero the cut is the diagonal covering
of the plane considered in FermatReduction.
-/

noncomputable section

namespace Cotangent.Fermat

open Matrix Set Filter Topology

abbrev A4 := Fin 4

def firstFour (r : A4) : J := r.castLE (by decide)

def Cover (x : W) (t : V) : Prop := ∀ j, row j t = x j ^ 12

def OnCover (x : W) : Prop := ∃ t, Cover x t

lemma cover_closed : IsClosed {x | OnCover x} := by
  let f : W → W := fun x j => x j ^ 12
  have hf : Continuous f := continuous_pi fun j => (continuous_apply j).pow 12
  have he : {x | OnCover x} = f ⁻¹' (LinearMap.range explicit.toLin' : Set W) := by
    ext x
    change (∃ t, ∀ j, row j t = x j ^ 12) ↔ ∃ t, explicit.toLin' t = f x
    exact exists_congr fun t => funext_iff.symm
  rw [he]
  exact (LinearMap.range explicit.toLin').closed_of_finiteDimensional.preimage hf

lemma OnCover.smul {x : W} (hx : OnCover x) (c : ℂ) : OnCover (c • x) := by
  obtain ⟨t, ht⟩ := hx
  refine ⟨c ^ 12 • t, fun j => ?_⟩
  change explicit j ⬝ᵥ c ^ 12 • t = _
  rw [dotProduct_smul, smul_eq_mul, Pi.smul_apply, smul_eq_mul, mul_pow]
  exact congrArg (c ^ 12 * ·) (ht j)

lemma cover_ell {x : W} {t : V} (h : Cover x t) :
    ell t = ∑ r : A4, x (firstFour r) ^ 12 := by
  rw [ell, h, h, h, h, Fin.sum_univ_four]
  rfl

/-- Coefficients of the perturbation. -/
structure Parameters where
  b : A16 → ℂ
  u : A4 → ℂ

namespace Parameters

variable (p : Parameters)

def R : W →L[ℂ] ℂ := ∑ j : A16, p.b j • ContinuousLinearMap.proj j.castSucc

def aux : W →L[ℂ] ℂ :=
  ∑ j : A16, ((((j : ℕ) : ℂ) + 1) * p.b j) • ContinuousLinearMap.proj j.castSucc

def G (ε : ℂ) : W →L[ℂ] ℂ := ContinuousLinearMap.proj 16 + ε • p.R

def L (ε : ℂ) (r : A4) : W →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (firstFour r) + (ε * p.u r) • p.aux

def F (ε : ℂ) (x : W) : ℂ := ∑ r, p.L ε r x ^ 12

/-- The derivative of the last cut divided by twelve. -/
def Df (ε : ℂ) (x : W) : W →L[ℂ] ℂ :=
  ∑ r, p.L ε r x ^ 11 • p.L ε r

def leading (ε : ℂ) (x : W) : ℂ :=
  ∑ r, p.u r * p.L ε r x ^ 11

def Cut (ε : ℂ) (x : W) : Prop := OnCover x ∧ p.G ε x = 0 ∧ p.F ε x = 0

lemma R_apply (x : W) : p.R x = ∑ j : A16, p.b j * x j.castSucc := by
  simp [R]

lemma aux_apply (x : W) :
    p.aux x = ∑ j : A16, (((j : ℕ) : ℂ) + 1) * p.b j * x j.castSucc := by
  simp [aux]

lemma G_apply (ε : ℂ) (x : W) : p.G ε x = x 16 + ε * p.R x := by
  simp [G]

lemma L_apply (ε : ℂ) (r : A4) (x : W) :
    p.L ε r x = x (firstFour r) + ε * p.u r * p.aux x := by
  simp [L]

lemma Df_apply (ε : ℂ) (x v : W) :
    p.Df ε x v = ∑ r, p.L ε r x ^ 11 * p.L ε r v := by
  simp [Df]

@[simp] lemma G_zero (x : W) : p.G 0 x = x 16 := by simp [G_apply]

@[simp] lemma L_zero (r : A4) (x : W) : p.L 0 r x = x (firstFour r) := by
  simp [L_apply]

lemma F_zero {x : W} {t : V} (h : Cover x t) : p.F 0 x = ell t := by
  simp [F, cover_ell h]

lemma Df_zero (x v : W) :
    p.Df 0 x v = ∑ r, x (firstFour r) ^ 11 * v (firstFour r) := by
  simp [Df_apply]

lemma F_deriv (ε : ℂ) (x : W) : HasFDerivAt (p.F ε) ((12 : ℂ) • p.Df ε x) x := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ)
    (fun r (_ : r ∈ Finset.univ) => ((p.L ε r).hasFDerivAt (x := x)).pow 12)
  unfold F Df
  simp only [Finset.smul_sum, smul_smul, nsmul_eq_mul, Nat.cast_ofNat,
    show (12 : ℕ) - 1 = 11 by rfl] at h ⊢
  exact h

lemma Cut.smul {ε : ℂ} {x : W} (h : p.Cut ε x) (c : ℂ) : p.Cut ε (c • x) := by
  refine ⟨h.1.smul c, ?_, ?_⟩
  · rw [map_smul, h.2.1, smul_zero]
  · have hh : p.F ε (c • x) = c ^ 12 * p.F ε x := by
      simp only [F, map_smul, smul_eq_mul, mul_pow, Finset.mul_sum]
    rw [hh, h.2.2, mul_zero]

end Parameters

/-- The diagonal surface before moving the two equations. -/
def Initial (x : W) : Prop :=
  OnCover x ∧ x 16 = 0 ∧ (∑ r : A4, x (firstFour r) ^ 12) = 0

lemma cut_zero (p : Parameters) (x : W) : p.Cut 0 x ↔ Initial x := by
  simp [Parameters.Cut, Initial, Parameters.F]

lemma initial_closed : IsClosed {x | Initial x} := by
  have h₁ : IsClosed {x : W | x 16 = 0} :=
    isClosed_eq (continuous_apply _) continuous_const
  have h₂ : IsClosed {x : W | (∑ r : A4, x (firstFour r) ^ 12) = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  exact cover_closed.inter (h₁.inter h₂)

lemma Initial.plane {x : W} (hx : Initial x) {t : V} (ht : Cover x t) :
    row 16 t = 0 ∧ ell t = 0 := by
  rw [ht, hx.2.1, cover_ell ht, hx.2.2]
  simp

lemma Initial.no_three {x : W} (hx : Initial x) (hn : x ≠ 0)
    (i j k : A16) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : x i.castSucc = 0) (hj : x j.castSucc = 0) : x k.castSucc ≠ 0 := by
  intro hk
  obtain ⟨t, ht⟩ := hx.1
  obtain ⟨hr, hs⟩ := hx.plane ht
  have ht0 : t = 0 := five_zero i j k hij hik hjk hr hs
    (by rw [ht, hi]; simp) (by rw [ht, hj]; simp) (by rw [ht, hk]; simp)
  apply hn
  funext l
  have hl := ht l
  rw [ht0, row, dotProduct_zero] at hl
  exact eq_zero_of_pow_eq_zero hl.symm

def sphereW : Set W := Metric.sphere (0 : W) 1

lemma compact_sphereW : IsCompact sphereW := isCompact_sphere _ _

lemma sphereW_ne {x : W} (hx : x ∈ sphereW) : x ≠ 0 := by
  intro he
  subst x
  simp [sphereW] at hx

lemma normalize {x : W} (hx : x ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ c • x ∈ sphereW := by
  have hn := norm_ne_zero_iff.mpr hx
  refine ⟨(‖x‖ : ℂ)⁻¹, inv_ne_zero (Complex.ofReal_ne_zero.mpr hn), ?_⟩
  simp [sphereW, norm_smul, hn]

/-- A compactness argument for choosing a single small parameter. -/
lemma uniform_near {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {K : Set Y} (hK : IsCompact K) {P : X → Y → Prop}
    (h : ∀ y ∈ K, ∀ᶠ q : X × Y in 𝓝 (x,y), P q.1 q.2) :
    ∀ᶠ z in 𝓝 x, ∀ y ∈ K, P z y := by
  let U := interior {q : X × Y | P q.1 q.2}
  have hU : ({x} : Set X) ×ˢ K ⊆ U := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    change a = x at ha
    subst a
    exact mem_interior_iff_mem_nhds.mpr (h b hb)
  obtain ⟨S, T, hs, _, hx, ht, hst⟩ :=
    generalized_tube_lemma isCompact_singleton hK isOpen_interior hU
  filter_upwards [hs.mem_nhds (hx (mem_singleton x))] with z hz
  intro y hy
  have hq : (z,y) ∈ {q : X × Y | P q.1 q.2} :=
    interior_subset (hst (show (z,y) ∈ S ×ˢ T from ⟨hz, ht hy⟩))
  exact hq

end Cotangent.Fermat

end

/-!
# Choosing coefficients by compactness

A weighted sum with coefficients 1, z, z², … is nonzero for all small
nonzero z provided its first possibly nonzero term is bounded away from
zero. We use a local version and the tube lemma. This avoids counting
points on the ramification divisor or assuming they are algebraic.
-/

noncomputable section

namespace Cotangent.Fermat

open Set Filter Topology

variable {m : ℕ}

def weighted (z : ℂ) (f : Fin m → ℂ) : ℂ := ∑ j : Fin m, z ^ (j : ℕ) * f j

lemma weighted_near {x : W} {f : W → Fin m → ℂ}
    (hf : ∀ j, Continuous fun y => f y j) (k : Fin m) (hk : f x k ≠ 0) :
    ∀ᶠ q : ℂ × W in 𝓝 (0, x), q.1 ≠ 0 →
      (∀ j, j < k → f q.2 j = 0) → weighted q.1 (f q.2) ≠ 0 := by
  let G (q : ℂ × W) := ∑ j : Fin m,
    if k ≤ j then q.1 ^ (j.val - k.val) * f q.2 j else 0
  have hc : Continuous G := by
    apply continuous_finsetSum
    intro j _
    by_cases h : k ≤ j
    · simp only [if_pos h]
      exact (continuous_fst.pow _).mul ((hf j).comp continuous_snd)
    · simp only [if_neg h]
      exact continuous_const
  have h0 : G (0,x) = f x k := by
    unfold G
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · simp
    intro j _ hj
    split
    · have hp : j.val - k.val ≠ 0 := by omega
      rw [zero_pow hp, zero_mul]
    · rfl
  have hn : G (0,x) ≠ 0 := h0.trans_ne hk
  filter_upwards [hc.continuousAt.eventually_ne hn] with q hq
  intro hz hl
  have he : weighted q.1 (f q.2) = q.1 ^ k.val * G q := by
    unfold weighted G
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : k ≤ j
    · rw [if_pos h, ← mul_assoc, ← pow_add, Nat.add_sub_of_le h]
    · rw [if_neg h, hl j (lt_of_not_ge h), mul_zero, mul_zero]
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ hz) hq

def initialSphere := sphereW ∩ {x | Initial x}

lemma compact_initial : IsCompact initialSphere := compact_sphereW.inter_right initial_closed

lemma pair_index (i j : A16) :
    ∃ k : Fin 3, k.val ≠ i.val ∧ k.val ≠ j.val ∧
      ∀ a : A16, a.val < k.val → a = i ∨ a = j := by
  revert i j
  decide +kernel

lemma coord_near {x : W} {i : J} (hi : x i ≠ 0) :
    ∀ᶠ q : ℂ × W in 𝓝 (0, x), q.2 i ≠ 0 :=
  ((continuous_apply i).comp continuous_snd).continuousAt.eventually_ne hi

lemma weighted_pairs (h₃ : 3 ≤ m) (hm : m ≤ 16) (n : ℕ) (hn : n ≠ 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ∀ x ∈ initialSphere, ∀ i j : A16,
      i ≠ j → x i.castSucc = 0 → x j.castSucc = 0 → z ≠ 0 →
        weighted z (fun r : Fin m => x (r.castLE hm).castSucc ^ n) ≠ 0 := by
  apply uniform_near compact_initial
  intro x hx
  refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
  by_cases hij : i = j
  · exact Eventually.of_forall (fun _ h => (h hij).elim)
  by_cases hi : x i.castSucc = 0
  · by_cases hj : x j.castSucc = 0
    · obtain ⟨k, hki, hkj, hp⟩ := pair_index i j
      let a := k.castLE h₃
      let b := a.castLE hm
      have hb : x b.castSucc ≠ 0 :=
        Initial.no_three hx.2 (sphereW_ne hx.1) i j b hij (fun h => hki (congrArg Fin.val h.symm))
          (fun h => hkj (congrArg Fin.val h.symm)) hi hj
      let f (y : W) (r : Fin m) := y (r.castLE hm).castSucc ^ n
      have hf : ∀ j, Continuous fun y => f y j := fun _ => (continuous_apply _).pow _
      have h := weighted_near (x := x) (f := f) hf a (pow_ne_zero n hb)
      filter_upwards [h] with q hq
      intro _ hi' hj' hz
      apply hq hz
      intro l hl
      rcases hp (l.castLE hm) (by exact hl) with he | he
      · unfold f
        rw [he, hi', zero_pow hn]
      · unfold f
        rw [he, hj', zero_pow hn]
    · filter_upwards [coord_near hj] with q hq
      exact fun _ _ he => (hq he).elim
  · filter_upwards [coord_near hi] with q hq
    exact fun _ he => (hq he).elim

def initialLeading (u : A4 → ℂ) (x : W) : ℂ :=
  ∑ r : A4, u r * x (firstFour r) ^ 11

def LeadingGood (u : A4 → ℂ) : Prop :=
  ∀ x ∈ initialSphere, ∀ i j : A16, i ≠ j →
    x i.castSucc = 0 → x j.castSucc = 0 → initialLeading u x ≠ 0

lemma leading_exists : ∃ u, LeadingGood u := by
  have hh := weighted_pairs (m := 4) (by decide) (by decide) 11 (by decide)
  have he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 := eventually_mem_nhdsWithin
  obtain ⟨z, hz, hz'⟩ := (he.and (hh.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨fun r => z ^ r.val, fun x hx i j h hi hj => hz' x hx i j h hi hj hz⟩

lemma single_index (i : A16) :
    ∃ k : A16, k ≠ i ∧ ∀ j, j < k → j = i := by
  revert i
  decide

lemma weighted_single {u : A4 → ℂ} (hu : LeadingGood u) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ∀ x ∈ initialSphere, ∀ i : A16, x i.castSucc = 0 →
      z ≠ 0 → weighted z (fun r : A16 => x r.castSucc) = 0 → initialLeading u x ≠ 0 := by
  apply uniform_near compact_initial
  intro x hx
  refine eventually_all.mpr fun i => ?_
  by_cases hi : x i.castSucc = 0
  · by_cases hc : initialLeading u x = 0
    · obtain ⟨k, hk, hp⟩ := single_index i
      have ha : x k.castSucc ≠ 0 := fun h => hu x hx i k hk.symm hi h hc
      have h := weighted_near (x := x) (f := fun y r => y r.castSucc)
        (fun _ => continuous_apply _) k ha
      filter_upwards [h] with q hq
      intro hi' hz he
      exact (hq hz (fun j hj => by rw [hp j hj]; exact hi') he).elim
    · have hcont : Continuous fun q : ℂ × W => initialLeading u q.2 := by
        unfold initialLeading
        fun_prop
      filter_upwards [hcont.continuousAt.eventually_ne
        (x := (0,x)) (y := 0) hc] with q hq
      exact fun _ _ _ => hq
  · filter_upwards [coord_near hi] with q hq
    exact fun he => (hq he).elim

namespace Parameters

variable (p : Parameters)

/-- Conditions at the initial fiber sufficient for the moving cut to
exclude every tangent vector in the kernel of the projection. -/
structure Ready : Prop where
  nonzero : ∀ i, p.b i ≠ 0
  pair_R : ∀ x ∈ initialSphere, ∀ i j : A16, i ≠ j →
    x i.castSucc = 0 → x j.castSucc = 0 → p.R x ≠ 0
  pair_lead : ∀ x ∈ initialSphere, ∀ i j : A16, i ≠ j →
    x i.castSucc = 0 → x j.castSucc = 0 → p.leading 0 x ≠ 0
  single_lead : ∀ x ∈ initialSphere, ∀ i : A16, x i.castSucc = 0 →
    p.R x = 0 → p.leading 0 x ≠ 0

lemma lead_initial (x : W) : p.leading 0 x = initialLeading p.u x := by
  simp [leading, initialLeading]

theorem ready_exists : ∃ p : Parameters, p.Ready := by
  obtain ⟨u, hu⟩ := leading_exists
  have hp := weighted_pairs (m := 16) (by decide) (by decide) 1 (by decide)
  have hs := weighted_single hu
  have he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 := eventually_mem_nhdsWithin
  obtain ⟨z, hz, hp', hs'⟩ :=
    (he.and ((hp.and hs).filter_mono nhdsWithin_le_nhds)).exists
  let p : Parameters := ⟨fun i => z ^ i.val, u⟩
  refine ⟨p, fun i => pow_ne_zero _ hz, ?_, ?_, ?_⟩
  · intro x hx i j hij hi hj
    rw [R_apply]
    have h := hp' x hx i j hij hi hj hz
    simp only [weighted, pow_one] at h
    exact h
  · intro x hx i j hij hi hj
    rw [lead_initial]
    exact hu x hx i j hij hi hj
  · intro x hx i hi hr
    rw [lead_initial]
    rw [R_apply] at hr
    exact hs' x hx i hi hz hr

end Parameters

end Cotangent.Fermat

end

/-!
# The exceptional directions at double ramification

A tangent vector in the kernel of the projection is supported on the
vanishing coordinates. For the two possible shapes of a double zero, an
explicit generator of the kernel of the first moving cut is tested against
the differential of the second cut.
-/

noncomputable section

namespace Cotangent.Fermat.Parameters

open Set Filter Topology

variable (p : Parameters)

def unit (i : J) : W := Pi.single i 1

def pair (i j : A16) : W := p.b j • unit i.castSucc - p.b i • unit j.castSucc

def mixed (ε : ℂ) (i : A16) : W :=
  unit i.castSucc - (ε * p.b i) • unit 16

lemma R_unit (i : A16) : p.R (unit i.castSucc) = p.b i := by
  simp [R_apply, unit, Pi.single_apply, Fin.castSucc_inj]

lemma R_last : p.R (unit 16) = 0 := by
  have hn (j : A16) : j.castSucc ≠ (16 : J) := Fin.castSucc_ne_last j
  simp [R_apply, unit, hn]

lemma aux_unit (i : A16) :
    p.aux (unit i.castSucc) = (((i : ℕ) : ℂ) + 1) * p.b i := by
  simp [aux_apply, unit, Pi.single_apply, Fin.castSucc_inj]

lemma aux_last : p.aux (unit 16) = 0 := by
  have hn (j : A16) : j.castSucc ≠ (16 : J) := Fin.castSucc_ne_last j
  simp [aux_apply, unit, hn]

lemma G_unit (ε : ℂ) (i : A16) : p.G ε (unit i.castSucc) = ε * p.b i := by
  have hn : (16 : J) ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
  rw [G_apply, R_unit, unit, Pi.single_apply, if_neg hn, zero_add]

lemma G_last (ε : ℂ) : p.G ε (unit 16) = 1 := by
  rw [G_apply, R_last, unit, Pi.single_eq_same, mul_zero, add_zero]

lemma aux_pair (i j : A16) :
    p.aux (p.pair i j) = (((i : ℕ) : ℂ) - (j : ℕ)) * p.b i * p.b j := by
  rw [pair, map_sub, map_smul, map_smul, aux_unit, aux_unit, smul_eq_mul, smul_eq_mul]
  ring

lemma aux_mixed (ε : ℂ) (i : A16) :
    p.aux (p.mixed ε i) = (((i : ℕ) : ℂ) + 1) * p.b i := by
  rw [mixed, map_sub, map_smul, aux_unit, aux_last, smul_zero, sub_zero]

/-- After division by the moving parameter the derivative has a continuous
extension even when the parameter vanishes. -/
def residual (ε : ℂ) (x v : W) : ℂ :=
  p.aux v * p.leading ε x +
    ε ^ 10 * ∑ r : A4, (p.u r * p.aux x) ^ 11 * v (firstFour r)

lemma Df_factored (ε : ℂ) (x v : W) (hv : ∀ j, x j ≠ 0 → v j = 0) :
    p.Df ε x v = ε * p.residual ε x v := by
  rw [Df_apply, residual, leading, mul_add]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [L_apply, L_apply]
  by_cases h : x (firstFour r) = 0
  · rw [h, zero_add]
    ring
  · rw [hv _ h]
    ring

lemma Df_pair (ε : ℂ) (x : W) (i j : A16)
    (hi : x i.castSucc = 0) (hj : x j.castSucc = 0) :
    p.Df ε x (p.pair i j) = ε * p.residual ε x (p.pair i j) := by
  apply Df_factored
  intro a ha
  have h₁ : a ≠ i.castSucc := fun h => ha (h.symm ▸ hi)
  have h₂ : a ≠ j.castSucc := fun h => ha (h.symm ▸ hj)
  simp [pair, unit, h₁, h₂]

lemma Df_mixed (ε : ℂ) (x : W) (i : A16)
    (hi : x i.castSucc = 0) (hj : x 16 = 0) :
    p.Df ε x (p.mixed ε i) = ε * p.residual ε x (p.mixed ε i) := by
  apply Df_factored
  intro a ha
  have h₁ : a ≠ i.castSucc := fun h => ha (h.symm ▸ hi)
  have h₂ : a ≠ (16 : J) := fun h => ha (h.symm ▸ hj)
  simp [mixed, unit, h₁, h₂]

lemma residual_zero (x v : W) : p.residual 0 x v = p.aux v * p.leading 0 x := by
  simp [residual]

lemma residual_cont {f : ℂ → W} (hf : Continuous f) :
    Continuous (fun q : ℂ × W => p.residual q.1 q.2 (f q.1)) := by
  unfold residual leading
  simp only [L_apply]
  fun_prop

lemma G_cont : Continuous (fun q : ℂ × W => p.G q.1 q.2) := by
  simp only [G_apply]
  fun_prop

lemma F_cont : Continuous (fun q : ℂ × W => p.F q.1 q.2) := by
  unfold F
  simp only [L_apply]
  fun_prop

lemma cut_closed : IsClosed {q : ℂ × W | p.Cut q.1 q.2} := by
  exact (cover_closed.preimage continuous_snd).inter
    ((isClosed_eq p.G_cont continuous_const).inter (isClosed_eq p.F_cont continuous_const))

/-- Local estimates on the initial surface extend uniformly to small cuts. -/
lemma move_cut {P : ℂ → W → Prop}
    (h : ∀ x ∈ initialSphere, ∀ᶠ q : ℂ × W in 𝓝 (0,x),
      q.1 ≠ 0 → p.Cut q.1 q.2 → P q.1 q.2) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ x ∈ sphereW, p.Cut ε x → P ε x := by
  have hh : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ x ∈ sphereW, ε ≠ 0 → p.Cut ε x → P ε x := by
    apply uniform_near compact_sphereW
    intro x hx
    by_cases hc : p.Cut 0 x
    · exact h x ⟨hx, (cut_zero p x).mp hc⟩
    · have hnot : ∀ᶠ q : ℂ × W in 𝓝 (0,x), ¬p.Cut q.1 q.2 :=
        p.cut_closed.isOpen_compl.mem_nhds hc
      filter_upwards [hnot] with q hq
      exact fun _ hh => (hq hh).elim
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with ε he hn
  exact fun x hx => he x hx hn

variable {p}

lemma Ready.near_pair (hp : p.Ready) {x : W} (hx : x ∈ initialSphere)
    (i j : A16) :
    ∀ᶠ q : ℂ × W in 𝓝 (0,x), q.1 ≠ 0 → p.Cut q.1 q.2 →
      i ≠ j → q.2 i.castSucc = 0 → q.2 j.castSucc = 0 →
      q.2 16 ≠ 0 ∧ p.Df q.1 q.2 (p.pair i j) ≠ 0 := by
  by_cases hij : i = j
  · exact Eventually.of_forall (fun _ _ _ h => (h hij).elim)
  by_cases hi : x i.castSucc = 0
  · by_cases hj : x j.castSucc = 0
    · have hR : ∀ᶠ q : ℂ × W in 𝓝 (0,x), p.R q.2 ≠ 0 :=
        (p.R.continuous.comp continuous_snd).continuousAt.eventually_ne
          (hp.pair_R x hx i j hij hi hj)
      have hd : (i.val : ℂ) - (j.val : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (fun h => hij (Fin.ext (Nat.cast_injective h)))
      have hr : p.residual 0 x (p.pair i j) ≠ 0 := by
        rw [residual_zero, aux_pair]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd (hp.nonzero i)) (hp.nonzero j))
          (hp.pair_lead x hx i j hij hi hj)
      have hu : ∀ᶠ q : ℂ × W in 𝓝 (0,x), p.residual q.1 q.2 (p.pair i j) ≠ 0 :=
        (p.residual_cont (f := fun _ => p.pair i j) continuous_const).continuousAt.eventually_ne hr
      filter_upwards [hR, hu] with q hq hu'
      intro hn hc _ hi' hj'
      constructor
      · intro hh
        have hg := hc.2.1
        rw [G_apply, hh, zero_add] at hg
        exact mul_ne_zero hn hq hg
      · rw [Df_pair _ _ _ _ _ hi' hj']
        exact mul_ne_zero hn hu'
    · filter_upwards [coord_near hj] with q hq
      exact fun _ _ _ _ he => (hq he).elim
  · filter_upwards [coord_near hi] with q hq
    exact fun _ _ _ he => (hq he).elim

lemma Ready.near_mixed (hp : p.Ready) {x : W} (hx : x ∈ initialSphere)
    (i : A16) :
    ∀ᶠ q : ℂ × W in 𝓝 (0,x), q.1 ≠ 0 → p.Cut q.1 q.2 →
      q.2 i.castSucc = 0 → q.2 16 = 0 → p.Df q.1 q.2 (p.mixed q.1 i) ≠ 0 := by
  by_cases hi : x i.castSucc = 0
  · by_cases hr : p.R x = 0
    · have hd : (i.val : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i.val
      have hh : p.residual 0 x (p.mixed 0 i) ≠ 0 := by
        rw [residual_zero, aux_mixed]
        exact mul_ne_zero (mul_ne_zero hd (hp.nonzero i)) (hp.single_lead x hx i hi hr)
      have hm : Continuous fun ε => p.mixed ε i := by
        unfold mixed
        fun_prop
      have hu : ∀ᶠ q : ℂ × W in 𝓝 (0,x), p.residual q.1 q.2 (p.mixed q.1 i) ≠ 0 :=
        (p.residual_cont hm).continuousAt.eventually_ne hh
      filter_upwards [hu] with q hq
      intro hn _ hi' hj'
      rw [Df_mixed _ _ _ _ hi' hj']
      exact mul_ne_zero hn hq
    · have hR : ∀ᶠ q : ℂ × W in 𝓝 (0,x), p.R q.2 ≠ 0 :=
        (p.R.continuous.comp continuous_snd).continuousAt.eventually_ne hr
      filter_upwards [hR] with q hq
      intro hn hc _ he
      have hg := hc.2.1
      rw [G_apply, he, zero_add] at hg
      exact (mul_ne_zero hn hq hg).elim
  · filter_upwards [coord_near hi] with q hq
    exact fun _ _ he => (hq he).elim

def NoTriple (x : W) : Prop :=
  ∀ i j k : A16, i ≠ j → i ≠ k → j ≠ k →
    x i.castSucc = 0 → x j.castSucc = 0 → x k.castSucc ≠ 0

lemma near_noTriple {x : W} (hx : x ∈ initialSphere) :
    ∀ᶠ q : ℂ × W in 𝓝 (0,x), NoTriple q.2 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
  by_cases hi : x i.castSucc = 0
  · by_cases hj : x j.castSucc = 0
    · by_cases hk : x k.castSucc = 0
      · exact Eventually.of_forall fun _ h h' h'' =>
          (Initial.no_three hx.2 (sphereW_ne hx.1) i j k h h' h'' hi hj hk).elim
      · filter_upwards [coord_near hk] with q hq
        exact fun _ _ _ _ _ => hq
    · filter_upwards [coord_near hj] with q hq
      exact fun _ _ _ _ he => (hq he).elim
  · filter_upwards [coord_near hi] with q hq
    exact fun _ _ _ he => (hq he).elim

structure Good (p : Parameters) (ε : ℂ) (x : W) : Prop where
  triples : NoTriple x
  pairs : ∀ i j : A16, i ≠ j → x i.castSucc = 0 → x j.castSucc = 0 →
    x 16 ≠ 0 ∧ p.Df ε x (p.pair i j) ≠ 0
  mixed : ∀ i : A16, x i.castSucc = 0 → x 16 = 0 → p.Df ε x (p.mixed ε i) ≠ 0

theorem Ready.good_near (hp : p.Ready) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ x ∈ sphereW, p.Cut ε x → p.Good ε x := by
  apply p.move_cut
  intro x hx
  have h₁ := eventually_all.mpr (fun i => eventually_all.mpr fun j => hp.near_pair hx i j)
  have h₂ := eventually_all.mpr fun i => hp.near_mixed hx i
  filter_upwards [near_noTriple hx, h₁, h₂] with q ht h₁' h₂'
  exact fun hn hc => ⟨ht, fun i j => h₁' i j hn hc, fun i => h₂' i hn hc⟩

end Cotangent.Fermat.Parameters

end

